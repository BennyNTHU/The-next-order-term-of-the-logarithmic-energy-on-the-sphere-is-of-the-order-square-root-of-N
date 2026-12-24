"""Step 1: energy gamma(theta, psi) of a straight grain boundary between two triangular crystals.  Numerical, not a proof.

Lattice spacing 1, energy sum_{i<j} G(x_i - x_j) with the Green function G of a flat torus (the planar form of -log|x|).  Two crystals fill the
two halves of an Lx x 2H torus, so there are two boundaries; gamma is the excess over the exact energy (Ewald sums) of the two perfect crystals,
divided by 2 Lx.  theta is the misorientation, psi the angle between the normal of the boundary and the nearest lattice direction of the mean lattice.
The points are relaxed from several relative shifts with small random displacements (L-BFGS on the GPU), and the lowest energy is kept.
  sym0   boundaries with psi = 0, theta from 0.7 to 30 degrees      sym0b  the same from 5 degrees on, with larger random displacements
  sym30  boundaries with psi = 30 degrees                            hcheck dependence on the height H
Usage:  wall_energy.py sym0 | sym0b | sym30 | hcheck | table        results in results/wall_energy.json (boundaries already there are skipped)
"""
import json, math, os, sys, time
import numpy as np
import cupy as cp
from scipy.special import exp1

EG = 0.5772156649015329; S3 = math.sqrt(3.0); A_CELL = S3 / 2
A1 = np.array([1.0, 0.0]); A2 = np.array([0.5, S3 / 2])
HFAC = 1.5                                       # height of a crystal: H = max(10, HFAC Lx)
CD = 1 / (8 * S3 * math.pi)                      # gamma(theta, 0) = CD theta (log(1/theta) + a(theta))
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "wall_energy.json")


def db():
    try: return json.load(open(OUT))
    except FileNotFoundError: return {}


def put(sec, key, val):
    d = db(); d.setdefault(sec, {})[key] = val; json.dump(d, open(OUT, "w"), indent=1)


class Ewald:
    """mean-zero periodic Green function for the lattice with basis columns of B: -Delta G = 2pi(delta - 1/|T|)"""

    def __init__(self, B, nr=4, nk=8, reach=8.0):
        self.B = np.asarray(B, float)
        self.T = abs(np.linalg.det(self.B))
        self.alpha = math.sqrt(math.pi / self.T)
        Bi = 2 * math.pi * np.linalg.inv(self.B).T          # reciprocal basis (columns)
        # image counts per direction: real space up to alpha r = reach, Fourier up to |k|/(2 alpha) = reach
        L1, L2 = np.linalg.norm(self.B[:, 0]), np.linalg.norm(self.B[:, 1])
        h1, h2 = self.T / L2, self.T / L1                      # spacing of the lattice lines
        nr1 = max(nr, int(math.ceil(reach / (self.alpha * h1))) + 1); nr2 = max(nr, int(math.ceil(reach / (self.alpha * h2))) + 1)
        k1, k2 = np.linalg.norm(Bi[:, 0]), np.linalg.norm(Bi[:, 1]); kd = (2 * math.pi) ** 2 / self.T
        nk1 = max(nk, int(math.ceil(2 * self.alpha * reach / (kd / k2))) + 1); nk2 = max(nk, int(math.ceil(2 * self.alpha * reach / (kd / k1))) + 1)
        i, j = np.meshgrid(np.arange(-nr1, nr1 + 1), np.arange(-nr2, nr2 + 1), indexing="ij")
        self.nv = (self.B @ np.stack([i.ravel(), j.ravel()])).T
        self.nv = self.nv[(self.nv ** 2).sum(1) <= (reach / self.alpha + L1 + L2) ** 2]
        i, j = np.meshgrid(np.arange(-nk1, nk1 + 1), np.arange(-nk2, nk2 + 1), indexing="ij")
        kv = (Bi @ np.stack([i.ravel(), j.ravel()])).T
        keep = ((np.abs(i.ravel()) + np.abs(j.ravel())) > 0) & ((kv ** 2).sum(1) <= (2 * self.alpha * reach) ** 2 * 1.2)
        kv = kv[keep]
        k2 = (kv ** 2).sum(1)
        self.kv, self.kc = kv, (2 * math.pi / self.T) * np.exp(-k2 / (4 * self.alpha ** 2)) / k2
        a = self.alpha
        n2 = (self.nv ** 2).sum(1); n2 = n2[n2 > 0]
        self.R0 = 0.5 * exp1(a * a * n2).sum() + self.kc.sum() - math.pi / (2 * a * a * self.T) - EG / 2 - math.log(a)

    def reduce(self, z):
        u = np.linalg.solve(self.B, np.asarray(z, float).reshape(-1, 2).T)
        return (self.B @ (u - np.round(u))).T

    def G(self, z, chunk=4000):
        z = self.reduce(z); out = np.empty(len(z)); a2 = self.alpha ** 2
        for s in range(0, len(z), chunk):
            zz = z[s:s + chunk]
            d2 = ((zz[:, None, :] + self.nv[None]) ** 2).sum(-1)
            re = 0.5 * exp1(a2 * d2).sum(1)
            fo = (np.cos(zz @ self.kv.T) * self.kc).sum(1)
            out[s:s + chunk] = re + fo - math.pi / (2 * a2 * self.T)
        return out


def theta_G(L, tau, z, mp_dps=30):
    """torus Green function from Jacobi theta_1, up to an additive constant: -log|th1(pi w|tau)| + pi (Im w)^2/Im tau"""
    import mpmath as mp
    mp.mp.dps = mp_dps
    q = mp.exp(1j * mp.pi * tau)
    out = []
    for zz in np.asarray(z).reshape(-1, 2):
        w = complex(zz[0], zz[1]) / L
        out.append(float(-mp.log(abs(mp.jtheta(1, mp.pi * w, q))) + mp.pi * w.imag ** 2 / tau.imag))
    return np.array(out)


# ----------------------------------------------------------------------------------------------- polygons


def lattice_basis(n=1):
    return np.stack([n * A1, n * A2], 1)


class Kernel:
    def __init__(self, Lx, Ly, nterm=5):
        self.Lx, self.Ly = Lx, Ly; self.tau = 1j * Ly / Lx; self.it = Ly / Lx
        self.q = math.exp(-math.pi * self.it); self.n = nterm
        ew = Ewald(np.diag([Lx, Ly]))
        self.R0 = ew.R0
        z = np.array([[0.37 * Lx, 0.21 * Ly], [0.11 * Lx, -0.33 * Ly]])
        self.C = float(np.mean(ew.G(z) - theta_G(Lx, self.tau, z)))        # G_T = theta form + C

    def energy_grad(self, X, chunk=2500):
        N = len(X); E = 0.0; gx_all = []; gy_all = []
        for s in range(0, N, chunk):
            Xi = X[s:s + chunk]
            dx = Xi[:, None, 0] - X[None, :, 0]; dy = Xi[:, None, 1] - X[None, :, 1]
            w = (dx + 1j * dy) / self.Lx
            mi = cp.round(w.imag / self.it); w = w - 1j * self.it * mi
            w = w - cp.round(w.real)
            v = math.pi * w
            th = cp.zeros_like(v); thp = cp.zeros_like(v)
            for k in range(self.n):
                c = (-1) ** k * 2 * self.q ** ((k + 0.5) ** 2)
                th += c * cp.sin((2 * k + 1) * v); thp += c * (2 * k + 1) * cp.cos((2 * k + 1) * v)
            idx = cp.arange(len(Xi)); th[idx, idx + s] = 1.0
            F = cp.log(th); Fp = (math.pi / self.Lx) * thp / th
            G = -F.real + math.pi * w.imag ** 2 / self.it
            G[idx, idx + s] = 0.0; Fp[idx, idx + s] = 0.0
            E += float(G.sum())
            gx = -Fp.real; gy = Fp.imag + 2 * math.pi * (w.imag * self.Lx) / (self.Lx ** 2 * self.it)
            gy[idx, idx + s] = 0.0
            gx_all.append(2 * gx.sum(1)); gy_all.append(2 * gy.sum(1))
            del dx, dy, w, mi, v, th, thp, F, Fp, G, gx, gy
        E += N * (N - 1) * self.C
        return E, cp.stack([cp.concatenate(gx_all), cp.concatenate(gy_all)], 1)


def ndefects(X, Lx, Ly):
    """number of vertices of Delaunay degree != 6 (periodic)"""
    from scipy.spatial import Delaunay
    X = X.copy(); X[:, 0] %= Lx; X[:, 1] %= Ly; n = len(X)
    big = np.concatenate([X + [a * Lx, b * Ly] for a in (-1, 0, 1) for b in (-1, 0, 1)])
    tri = Delaunay(big); off = 4 * n
    E = set()
    for t in tri.simplices:
        for i in range(3):
            a, b = t[i], t[(i + 1) % 3]
            if off <= a < off + n: E.add((a, b))
            if off <= b < off + n: E.add((b, a))
    deg = np.zeros(n, int); psi = np.zeros(n, complex)
    for a, b in E:
        deg[a - off] += 1; d = big[b] - big[a]; psi[a - off] += np.exp(6j * math.atan2(d[1], d[0]))
    H = Ly / 2
    g1 = (X[:, 1] > 0.25 * H) & (X[:, 1] < 0.75 * H); g2 = (X[:, 1] > 1.25 * H) & (X[:, 1] < 1.75 * H)
    mis = abs(math.degrees(np.angle(psi[g2].sum() / psi[g1].sum())) / 6)
    return int((deg != 6).sum()), mis


def rot(a): return np.array([[math.cos(a), -math.sin(a)], [math.sin(a), math.cos(a)]])


def vec(i, j): return i * A1 + j * A2


def geometry(i1, j1, i2, j2):
    """misorientation theta (deg, signed, in (-30,30]), inclination psi (deg, in [0,30]), lengths, strain; v2 replaced by the
    60-degree rotation closest in angle to v1"""
    v1 = vec(i1, j1); v2 = vec(i2, j2)
    p1 = math.atan2(v1[1], v1[0]); p2 = math.atan2(v2[1], v2[0])
    d = math.degrees(p1 - p2); k = round(d / 60.0); p2 += math.radians(60 * k); d -= 60 * k
    l1, l2 = float(np.linalg.norm(v1)), float(np.linalg.norm(v2))
    pm = math.degrees(0.5 * (p1 + p2))
    psi = abs((pm + 90 + 30) % 60 - 30)
    return dict(theta=d, psi=psi, l1=l1, l2=l2, p1=p1, p2=p2, Lx=0.5 * (l1 + l2), strain=abs(l1 - l2) / (l1 + l2))


def strip(B, Lx, y0, m, s, shift):
    """the m points of the lattice with basis columns B (which has the vector (Lx,0)) in y0 <= y < y0 + m s, x mod Lx"""
    rng = int((m * s + Lx) / 0.5) + 6
    I, J = np.meshgrid(np.arange(-rng, rng), np.arange(-rng, rng), indexing="ij")
    P = (B @ np.stack([I.ravel(), J.ravel()])).T + shift
    P = P[(P[:, 1] >= y0 - 1e-9) & (P[:, 1] < y0 + m * s - 1e-9)]
    P[:, 0] = np.mod(P[:, 0], Lx); P[P[:, 0] > Lx - 1e-8, 0] -= Lx
    key = np.round(P / 1e-7).astype(np.int64)
    _, u = np.unique(key, axis=0, return_index=True); P = P[np.sort(u)]
    assert len(P) == m, (len(P), m)
    return P


def bicrystal(i1, j1, i2, j2, Hmin=10.0, hfac=HFAC, t=0.0, ty=0.0, Lx_override=None):
    g = geometry(i1, j1, i2, j2)
    Lx = Lx_override or g["Lx"]; s = A_CELL / Lx
    m = int(math.ceil(max(Hmin, hfac * Lx) / s)); H = m * s
    B0 = lattice_basis(1)
    Bs = []
    for p, l in ((g["p1"], g["l1"]), (g["p2"], g["l2"])):
        F = np.diag([Lx / l, l / Lx]); Bs.append(F @ rot(-p) @ B0)
    P1 = strip(Bs[0], Lx, 0.0, m, s, np.zeros(2))
    P2 = strip(Bs[1], Lx, H, m, s, np.array([t * Lx, ty * s]))
    X = np.concatenate([P1, P2])
    return X, Lx, 2 * H, Bs, g


def ref_energy(Bs, N1, N2, ker):
    """2V + ... of the two homogeneously strained perfect lattices: 2V_ref = sum_g N_g c(F_g B) - N R_T(0)"""
    return N1 * Ewald(Bs[0]).R0 + N2 * Ewald(Bs[1]).R0 - (N1 + N2) * ker.R0


def mirror_partner(n, k):
    """lattice coordinates of the mirror image of n a1 + k a2 across the x-axis"""
    v = vec(n, k); w = np.array([v[0], -v[1]])
    j = w[1] / (S3 / 2); i = w[0] - 0.5 * j
    return int(round(i)), int(round(j))


def lbfgs_plane(X, ker, gtol, maxit, M=25):
    """L-BFGS with backtracking/secant line search on energy and derivative; everything on the GPU"""
    E, g = ker.energy_grad(X); S, Y = [], []
    for it in range(maxit):
        gm = float(cp.abs(g).max())
        if gm < gtol: break
        q = g.copy(); al = []
        for s, y, r in reversed(list(zip(S, Y, RH := [1 / float(cp.vdot(a, b)) for a, b in zip(S, Y)]))):
            a = r * float(cp.vdot(s, q)); al.append((a, r, s, y)); q -= a * y
        q *= float(cp.vdot(S[-1], Y[-1]) / cp.vdot(Y[-1], Y[-1])) if S else 0.02 / max(gm, 1e-30)
        for a, r, s, y in reversed(al): q += (a - r * float(cp.vdot(y, q))) * s
        d = -q; d0 = float(cp.vdot(g, d))
        if d0 >= 0: S, Y = [], []; d = -g * 0.02 / gm; d0 = float(cp.vdot(g, d))
        a = min(1.0, 0.2 / float(cp.abs(d).max()))
        for _ in range(12):
            Xn = X + a * d; En, gn = ker.energy_grad(Xn); d1 = float(cp.vdot(gn, d))
            if En <= E + 1e-4 * a * d0 + 1e-10 and (abs(d1) <= 0.9 * abs(d0) or d1 < 0): break
            a = a * d0 / (d0 - d1) if d1 > 0 else a * 0.4
        s = Xn - X; y = gn - g
        if float(cp.vdot(s, y)) > 1e-30:
            S.append(s); Y.append(y)
            if len(S) > M: S.pop(0); Y.pop(0)
        X, E, g = Xn, En, gn
    return E, X, it, float(cp.abs(g).max())


def wall(sec, i1, j1, i2, j2, nt, sig=0.03, gtol=1e-5, maxit=4000, hfac=1.5, tag=None, tlim=1500):
    key = tag or f"{i1},{j1}|{i2},{j2}"
    if key in db().get(sec, {}): return
    t0 = time.time(); best = None; runs = []
    for it in range(nt):
        X, Lx, Ly, Bs, g = bicrystal(i1, j1, i2, j2, t=it / nt, ty=0.5 * (it % 2), hfac=hfac)
        ker = Kernel(Lx, Ly); N = len(X)
        if N > 6000: ker_chunk = max(200, int(6e7 / N)); eg = ker.energy_grad; ker.energy_grad = lambda x, c=ker_chunk, f=eg: f(x, c)
        ref = ref_energy(Bs, N // 2, N // 2, ker)
        X = X + sig * np.random.default_rng(it).normal(size=X.shape)
        E, Xr, nit, gm = lbfgs_plane(cp.asarray(X), ker, gtol, maxit)
        gam = (E - ref) / 2 / (2 * Lx); nd, mis = ndefects(cp.asnumpy(Xr), Lx, Ly); th = abs(g["theta"])
        ok = nd >= 4 and abs(mis - th) <= 0.2 * th
        runs.append(dict(t=it, gamma=gam, defects=nd, mis=mis, ok=bool(ok), iters=nit, maxgrad=gm))
        if ok and (best is None or gam < best): best = gam
        if time.time() - t0 > tlim: break
    if best is None: print(key, "no valid relaxation", runs, flush=True); return
    t = math.radians(abs(g["theta"])); w = math.cos(math.radians(g["psi"])) + math.sin(math.radians(g["psi"])) / S3
    rec = dict(theta_deg=abs(g["theta"]), psi_deg=g["psi"], strain=g["strain"], gamma=best, N=N, Lx=Lx, a_eff=best / (CD * t) - w * math.log(1 / t),
               spread=max(r["gamma"] for r in runs if r["ok"]) / best - 1, nruns=len(runs), runs=runs, secs=time.time() - t0)
    print(f"{key:18s} th {rec['theta_deg']:.4f} psi {rec['psi_deg']:.2f} N {N} gamma {best:.7f} a_eff {rec['a_eff']:.4f} spread {rec['spread']:.3f} "
          f"it {runs[-1]['iters']} |g| {runs[-1]['maxgrad']:.1e} {rec['secs']:.0f}s", flush=True)
    put(sec, key, rec)


def sym(sec, n, k, **kw): i2, j2 = mirror_partner(n, k); wall(sec, n, k, i2, j2, **kw)


def fam0(thmin, thmax):
    out = {}
    for j in range(1, 12):
        for k in range(1, 100):
            if (j - k) % 2: continue
            n = (j - k) // 2
            if math.gcd(n, k) != 1: continue
            th = 2 * math.degrees(math.atan2(j, k * S3)); L = math.sqrt(j * j + 3 * k * k) / 2
            if thmin <= th <= thmax and L < 85: out[(n, k)] = (th, L)
    return out


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "sym0":
        for m in (3, 4, 6, 8, 10, 14, 18, 23, 28, 33): sym("sym0", -m, 2 * m + 1, nt=4 if m < 20 else 2)
        sel = [(nk, tl) for nk, tl in fam0(5.0, 30.0).items() if tl[1] < 16]
        for (n, k), (th, L) in sorted(sel, key=lambda t: t[1][1]): sym("sym0", n, k, nt=8)
        sym("sym0", -46, 93, nt=1)
    elif c == "sym0b":                                       # uncertainty of sym0: 3 x 12 relaxations with larger random displacements
        for (n, k) in ((-6, 13), (-5, 11), (-4, 9), (-3, 7), (-5, 12), (-7, 17), (-2, 5), (-5, 13), (-3, 8), (-4, 11), (-1, 3), (-5, 16), (-3, 10), (-2, 7), (-3, 11)):
            for q, sg in enumerate((0.06, 0.12, 0.2)): sym("sym0b", n, k, nt=12, sig=sg, tag=f"{n},{k}_sig{sg}")
    elif c == "sym30":
        for n in (3, 4, 5, 6, 8, 12, 15, 20, 27, 38, 55): sym("sym30", n, 1, nt=6 if n < 30 else 3)
    elif c == "hcheck":
        for h in (1.0, 1.5, 2.5, 3.5): sym("hcheck", -10, 21, nt=4, hfac=h, tag=f"-10,21_H{h}")
    elif c == "table":
        d = db()
        for s in ("sym0", "sym30", "hcheck"):
            for k, r in sorted(d.get(s, {}).items(), key=lambda t: t[1]["theta_deg"]):
                t = math.radians(r["theta_deg"]); w = math.cos(math.radians(r["psi_deg"])) + math.sin(math.radians(r["psi_deg"])) / S3
                print(f"{s:6s} {k:18s} {r['theta_deg']:8.4f} {r['psi_deg']:6.2f} {r['gamma']:.7f} a_eff {r['a_eff']:.4f} a_eff/w {r['a_eff']/w:.4f} spread {r['spread']:.3f}")
