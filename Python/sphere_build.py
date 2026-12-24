"""Step 3: a configuration of points from a pattern of grain boundaries.  Numerical, not a proof.
The sphere minus the tree is simply connected.  A map from it to the plane whose derivative is close to the rotations given by the pattern is computed
as an as-rigid-as-possible map on a refined mesh; the points are the preimages of ONE triangular lattice.  Boundary edges with less than `weld`
dislocations are welded: Phi+ = R(60k) Phi- + lattice vector.  Points closer than 0.55 rho are dropped.
Usage: sphere_build.py PATTERN.npz REFINE NTARGET OUT.npy"""
import math, sys, numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.sparse.csgraph import connected_components
from scipy.spatial import cKDTree
from wall_tree import load_pattern
nr = lambda v: v / np.linalg.norm(v, axis=-1, keepdims=True); S3 = math.sqrt(3)
def transport(t, a, b):
    ax = np.cross(a, b); s = np.linalg.norm(ax, axis=-1, keepdims=True); c = (a * b).sum(-1, keepdims=True); ax = ax / np.where(s < 1e-15, 1, s); return np.where(s < 1e-15, t, t * c + np.cross(ax, t) * s + ax * (ax * t).sum(-1, keepdims=True) * (1 - c))
def build(fn, refine, Nt, seed=0, weld=0.7, iters=60, verbose=True):
    z = load_pattern(fn); P, T, par, al, A = z["P"], z["T"].astype(np.int64), z["par"], z["al"], z["A"]; rho = math.sqrt(8 * math.pi / S3 / Nt)
    C = nr(P[T].sum(1)); fr = nr(np.cross(C, np.array([0.3, 0.5, 0.8]))); d = fr * np.cos(al)[:, None] + np.cross(C, fr) * np.sin(al)[:, None]
    i = np.nonzero(par >= 0)[0]; L = 2 * np.arcsin(np.linalg.norm(P[i] - P[par[i]], axis=1) / 2); nd = np.abs(A[i]) * L / rho; cut = {}           # edge -> 1 cut, 2 weld
    for a, b, x in zip(i, par[i], nd): cut[(min(a, b), max(a, b))] = (2 if x < weld else 1, a, b)
    if verbose: print(f"tree edges {len(i)}, welded {int((nd<weld).sum())}, dislocations on the walls ~{nd.sum():.0f}")
    for _ in range(refine):
        n = len(P); he = np.stack([T, np.roll(T, -1, 1)], -1).reshape(-1, 2); lo, hi = he.min(1), he.max(1); uk, inv = np.unique(lo * n + hi, return_inverse=True); eu, ev = uk // n, uk % n; P2 = np.concatenate([P, nr(P[eu] + P[ev])]); m = (n + inv).reshape(-1, 3)
        c2 = {}; 
        for a, b, k in zip(eu.tolist(), ev.tolist(), range(len(eu))):
            f = cut.get((a, b))
            if f: c2[(a, n + k)] = f; c2[(b, n + k)] = f
        cut = c2; Tn = np.concatenate([np.stack([T[:, 0], m[:, 0], m[:, 2]], 1), np.stack([m[:, 0], T[:, 1], m[:, 1]], 1), np.stack([m[:, 2], m[:, 1], T[:, 2]], 1), m]); C2 = nr(P2[Tn].sum(1)); d = transport(np.tile(d, (4, 1)), np.tile(C, (4, 1)), C2); P, T, C = P2, Tn, C2
    n, nt = len(P), len(T); he = np.stack([T, np.roll(T, -1, 1)], -1).reshape(-1, 2); lo, hi = he.min(1), he.max(1); o = np.argsort(lo * n + hi, kind="stable"); h1, h2 = o[0::2].copy(), o[1::2].copy(); cv = np.array([cut.get((a, b), (0, 0, 0)) for a, b in zip(lo[h1].tolist(), hi[h1].tolist())]); flag = cv[:, 0]; cid = cv[:, 1] * n + cv[:, 2]
    sw = ((P[he[h1, 1]] - P[he[h1, 0]]) * (P[cv[:, 2]] - P[cv[:, 1]])).sum(1) < 0; h1[sw], h2[sw] = h2[sw], h1[sw].copy()        # h1 = the half edge on the left of the coarse wall edge
    cor = lambda h: (h, h // 3 * 3 + (h % 3 + 1) % 3)                             # corner ids of the half edge start and end
    a1, b1 = cor(h1); a2, b2 = cor(h2); fr0 = flag == 0; I = np.concatenate([a1[fr0], b1[fr0]]); J = np.concatenate([b2[fr0], a2[fr0]]); nc, lab = connected_components(sp.coo_matrix((np.ones(len(I)), (I, J)), shape=(3 * nt, 3 * nt)), directed=False); Tc = lab.reshape(nt, 3)
    # local 2D coordinates of the triangles in the frame (d, n x d)
    e2 = np.cross(C, d); X = np.stack([((P[T] - C[:, None]) * d[:, None]).sum(-1), ((P[T] - C[:, None]) * e2[:, None]).sum(-1)], -1); rows, cols, vals, ew = [], [], [], []
    E = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]; W = []
    for a, b, c in E: u, v = X[:, a] - X[:, c], X[:, b] - X[:, c]; W.append(0.5 * (u * v).sum(1) / (u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0]))
    for (a, b, c), w in zip(E, W): ia, ib = Tc[:, a], Tc[:, b]; rows += [ia, ib, ia, ib]; cols += [ia, ib, ib, ia]; vals += [w, w, -w, -w]
    Lap = sp.coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(nc, nc)).tocsc(); K = sp.kron(Lap, sp.identity(2), format="csc"); om = np.zeros(nt)
    def glob(lu, om, extra=None):
        cs, sn = np.cos(om), np.sin(om); B = np.zeros((nc, 2))
        for (a, b, c), w in zip(E, W): dx = X[:, a] - X[:, b]; r = np.stack([cs * dx[:, 0] - sn * dx[:, 1], sn * dx[:, 0] + cs * dx[:, 1]], 1) * w[:, None]; np.add.at(B, Tc[:, a], r); np.add.at(B, Tc[:, b], -r)
        b = B.ravel(); b = b if extra is None else b + extra; return lu.solve(b).reshape(nc, 2)
    def loc(F):
        s = c = 0
        for (a, b, _), w in zip(E, W): dx, df = X[:, a] - X[:, b], F[Tc[:, a]] - F[Tc[:, b]]; c = c + w * (dx * df).sum(1); s = s + w * (dx[:, 0] * df[:, 1] - dx[:, 1] * df[:, 0])
        return np.arctan2(s, c)
    pin = sp.coo_matrix(([1e-9, 1e-9], ([0, 1], [0, 1])), shape=(2 * nc, 2 * nc)).tocsc(); lu = splu(K + pin)
    for it in range(iters): F = glob(lu, om); om = loc(F)
    # welds: match the two sides up to a lattice symmetry
    w = np.nonzero(flag == 2)[0]; lat = rho * np.array([[1.0, 0.5], [0, S3 / 2]]); ex = None
    if len(w):
        t1, t2 = h1[w] // 3, h2[w] // 3; X0 = nr(P[lo[h1[w]]] + P[hi[h1[w]]]); u1, u2 = transport(d[t1], C[t1], X0), transport(d[t2], C[t2], X0); ang = np.arctan2((np.cross(u2, u1) * X0).sum(1), (u1 * u2).sum(1)); kk = np.round(ang / (math.pi / 3)); base = -kk * math.pi / 3
        pa = np.concatenate([a1[w], b1[w]]); pb = np.concatenate([b2[w], a2[w]]); k2 = np.concatenate([base, base]); va, vb = lab[pa], lab[pb]
        cs, sn = np.cos(k2), np.sin(k2); rot = lambda G: np.stack([cs * G[:, 0] - sn * G[:, 1], sn * G[:, 0] + cs * G[:, 1]], 1); tau = F[va] - rot(F[vb])
        key = np.concatenate([cid[w], cid[w]]); lam = np.zeros((len(va), 2))                    # one lattice vector per coarse wall edge
        for q in np.unique(key): s = key == q; m = tau[s].mean(0); lam[s] = lat @ np.round(np.linalg.solve(lat, m))
        wt = 1e3; m = len(va); r = np.arange(m); Rg = []
        ix = lambda v, k: 2 * v + k; one = np.ones(m); D = sp.coo_matrix((np.concatenate([one, -cs, sn, one, -sn, -cs]), (np.concatenate([2 * r, 2 * r, 2 * r, 2 * r + 1, 2 * r + 1, 2 * r + 1]), np.concatenate([ix(va, 0), ix(vb, 0), ix(vb, 1), ix(va, 1), ix(vb, 0), ix(vb, 1)]))), shape=(2 * m, 2 * nc)).tocsc()
        lu = splu((K + wt * D.T @ D + pin).tocsc()); ex = wt * (D.T @ lam.ravel())
        for it in range(iters): F = glob(lu, om, ex); om = loc(F)
    en = 0.0
    for (a, b, c), ww in zip(E, W): dx, df = X[:, a] - X[:, b], F[Tc[:, a]] - F[Tc[:, b]]; r = df - np.stack([np.cos(om) * dx[:, 0] - np.sin(om) * dx[:, 1], np.sin(om) * dx[:, 0] + np.cos(om) * dx[:, 1]], 1); en += (ww * (r ** 2).sum(1)).sum()
    # strain energy density 2 mu |e|^2 with sum |D Phi - R|^2 = |e|^2: V = mu * int |DPhi - R|^2, mu = N/(32 pi)
    el = Nt / (32 * math.pi) * en
    # pull back the lattice
    off = np.random.default_rng(seed).uniform(0, 1, 2); G = F[Tc]; inv = np.linalg.inv(lat); Q = (G @ inv.T) + off; mn = np.floor(Q.min(1)).astype(int); mx = np.ceil(Q.max(1)).astype(int); pts = []; sz = (mx - mn + 1); M1, M2 = sz[:, 0].max(), sz[:, 1].max(); det = (Q[:, 1, 0] - Q[:, 0, 0]) * (Q[:, 2, 1] - Q[:, 0, 1]) - (Q[:, 1, 1] - Q[:, 0, 1]) * (Q[:, 2, 0] - Q[:, 0, 0])
    for p in range(M1):
        for q in range(M2):
            y = mn + np.array([p, q]); r = y - Q[:, 0]; u, v = Q[:, 1] - Q[:, 0], Q[:, 2] - Q[:, 0]; l1 = (r[:, 0] * v[:, 1] - r[:, 1] * v[:, 0]) / det; l2 = (u[:, 0] * r[:, 1] - u[:, 1] * r[:, 0]) / det; ok = (l1 >= 0) & (l2 >= 0) & (l1 + l2 < 1)
            if ok.any(): k = np.nonzero(ok)[0]; pts.append((1 - l1[k] - l2[k])[:, None] * P[T[k, 0]] + l1[k][:, None] * P[T[k, 1]] + l2[k][:, None] * P[T[k, 2]])
    Y = nr(np.concatenate(pts)); n0 = len(Y); pr = cKDTree(Y).query_pairs(0.55 * rho, output_type="ndarray"); drop = set()
    for a, b in pr:
        if a not in drop and b not in drop: drop.add(b)
    Y = np.delete(Y, sorted(drop), 0)
    if verbose: print(f"{fn}: fine triangles {nt}, points {n0} - {len(drop)} dropped = {len(Y)} (target {Nt}); elastic estimate {el:.3f}, inverted {int((det<0).sum())}, weld misfit {np.abs(tau - lam).max() / rho if len(w) else 0:.2f} rho", flush=True)
    return Y
if __name__ == "__main__": np.save(sys.argv[4], build(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])))
