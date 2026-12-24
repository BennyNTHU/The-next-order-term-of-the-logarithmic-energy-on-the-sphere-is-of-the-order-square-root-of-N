"""Step 2: patterns of grain boundaries on the sphere with small energy.  Numerical, not a proof.

Cost of a pattern: the integral of gamma(theta, psi) over its boundaries, gamma(theta, psi) = gamma(theta, 0) [1 + b(theta) (w(psi) - 1)], with
w = cos psi + sin psi/sqrt3 and the table results/wall_energy_table.json.  A pattern is a triangulation with movable nodes, a spanning tree of its
edges (see wall_tree.py) and one lattice angle per triangle.  Steps: (1) simulated annealing of the tree with the exact inclinations;
(2) relaxation of the nodes (exact gradient, L-BFGS), with the tail as a function of the shape of the cells; (3) refinement f -> 2f; again (1), (2).
Usage: wall_pattern.py run START f0 levels seed [sweeps] [Tfac]     START: free (random tree), ico (12 basins), rnd, oct (random tree, other meshes)
       wall_pattern.py table
Results in results/wall_pattern.json, patterns in patterns/.  Environment: TAG (added to the names).
The best pattern: wall_pattern.py run free 7 5 6 20000 3   (about 50 minutes; its first level takes about a minute)"""
import ctypes, json, math, os, sys, time
import numpy as np
import torch
from scipy.optimize import minimize
import wall_tree as M

torch.set_num_threads(1); torch.set_default_dtype(torch.float64)
DATA, CFAC, CD, P60, S3 = M.DATA, M.CFAC, M.CD, M.P60, M.S3; OUT = os.path.join(M.RES, "wall_pattern.json")
KN = M.KNOTS; U0, U1 = KN["tail_u0"], KN["tail_u1"]
wrap = lambda a: (a + P60 / 2) % P60 - P60 / 2
nr = lambda v: v / np.linalg.norm(v, axis=-1, keepdims=True)


def btable(n=4096):
    th = np.linspace(0, P60 / 2 * 1.0001, n); k = np.array(KN["b_knots"]); return np.ascontiguousarray(np.interp(th, np.radians(k[:, 0]), k[:, 1]))


def transport(t, a, b):
    ax = np.cross(a, b); s = np.linalg.norm(ax, axis=-1, keepdims=True); c = (a * b).sum(-1, keepdims=True); ax = ax / np.where(s < 1e-15, 1, s)
    return np.where(s < 1e-15, t, t * c + np.cross(ax, t) * s + ax * (ax * t).sum(-1, keepdims=True) * (1 - c))


def sang(u, v, x): return np.arctan2((np.cross(u, v) * x).sum(-1), (u * v).sum(-1))


class Tri:
    """triangulation with frames, dual connection, node masses, first moments"""
    def __init__(s, P, T):
        s.P, s.T = P, T; n, nt = len(P), len(T)
        he = np.stack([T, np.roll(T, -1, 1)], -1).reshape(-1, 2); t_of = np.repeat(np.arange(nt), 3)
        lo, hi = he.min(1), he.max(1); key = lo.astype(np.int64) * n + hi; uk, inv = np.unique(key, return_inverse=True); ne = len(uk)
        s.eu, s.ev = (uk // n).astype(np.int32), (uk % n).astype(np.int32); s.te = inv.reshape(nt, 3).astype(np.int32)
        left = he[:, 0] == lo; s.LR = np.zeros((ne, 2), np.int32); s.LR[inv[left], 0] = t_of[left]; s.LR[inv[~left], 1] = t_of[~left]
        a = np.concatenate([s.eu, s.ev]); b = np.concatenate([s.ev, s.eu]); e = np.tile(np.arange(ne), 2); o = np.argsort(a, kind="stable")
        s.adj, s.adje = b[o].astype(np.int32), e[o].astype(np.int32); s.adjp = np.searchsorted(a[o], np.arange(n + 1)).astype(np.int32); s.n, s.ne, s.nt = n, ne, nt
        s.geom()

    def geom(s):
        P, T = s.P, s.T; C = nr(P[T].sum(1)); fr = nr(np.cross(C, np.array([0.3, 0.5, 0.8]))); X = nr(P[s.eu] + P[s.ev]); N = np.cross(X, nr(P[s.ev] - P[s.eu])); N = nr(N)
        s.X, s.N, s.C, s.fr = X, N, C, fr; s.be = np.stack([sang(transport(fr[s.LR[:, k]], C[s.LR[:, k]], X), N, X) for k in (0, 1)], 1)
        s.L = 2 * np.arcsin(np.linalg.norm(P[s.eu] - P[s.ev], axis=1) / 2)
        m, mom = cells(torch.tensor(P), torch.tensor(T.astype(np.int64)), s.n); s.m, s.mom = m.numpy(), mom.numpy()

    def rowdir(s, al, A, par, pe):
        """for every tree edge i -> par[i]: unit tangent vector (at the edge midpoint) along the row of the mean lattice nearest to the wall normal"""
        i = np.nonzero(par >= 0)[0]; e = pe[i]; j = np.where(s.eu[e] == i, A[i], -A[i]); psi = wrap(s.be[e, 1] - al[s.LR[e, 1]] + 0.5 * wrap(j))
        N, X = s.N[e], s.X[e]; c = np.cos(psi)[:, None]; sn = np.sin(psi)[:, None]
        return i, e, N * c - np.cross(X, N) * sn, psi          # normal rotated back by psi = lattice row


def cells(P, T, n):
    a, b, c = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]; nrm = lambda v: v / v.norm(dim=-1, keepdim=True); C = nrm(a + b + c); m = torch.zeros(n); mom = torch.zeros(n)
    def tri(x, y, z): return 2 * torch.atan2((x * torch.linalg.cross(y, z)).sum(-1), 1 + (x * y).sum(-1) + (y * z).sum(-1) + (z * x).sum(-1))
    for k in range(3):
        p, q, r = (a, b, c)[k], (a, b, c)[(k + 1) % 3], (a, b, c)[(k + 2) % 3]
        for Xm, sg in ((nrm(p + q), 1), (nrm(p + r), -1)):
            ar = sg * tri(p, Xm, C); d1 = Xm - p; d2 = C - p; md = (d1.norm(dim=-1) + d2.norm(dim=-1) + (d1 + d2).norm(dim=-1)) / 6
            m = m.index_add(0, T[:, k], ar); mom = mom.index_add(0, T[:, k], ar * md)
    return m, mom


def _mu():
    s = 1 / S3; d1, d2 = 0.5, s; mid = math.hypot(0.5 + 0.5, 0.5 * s); return S3 / 2 * (d1 + d2 + mid) / 6          # regular hexagonal cell, same quadrature, h = 1


MU = _mu()


def tail_t(m, mom):
    h = torch.sqrt(m.clamp_min(1e-12) * 2 / S3); return (CD * (U0 + U1 * torch.log(1 / h ** 2)) * (S3 / 2) / MU * mom).sum()


class Pat:
    def __init__(s, G, par, pe, al): s.G, s.par, s.pe, s.al, s.A = G, par, pe, al, np.zeros(G.n); s.tab = M.a_table(float(os.environ.get("GSHIFT", 0))); s.bt = btable()

    def anneal(s, T0, T1, moves, seed):
        G = s.G; L = M.lib(); L.anneal_psi.restype = ctypes.c_double; st = np.zeros(2, np.int64); p = M.ptr; t, dt = s.tab
        s.LRc = np.ascontiguousarray(G.LR); s.bec = np.ascontiguousarray(G.be); s.tec = np.ascontiguousarray(G.te)
        s.par = np.ascontiguousarray(s.par, np.int32).copy(); s.pe = np.ascontiguousarray(s.pe, np.int32).copy(); s.al = np.ascontiguousarray(s.al, float).copy(); A = np.zeros(G.n)
        s.E = L.anneal_psi(G.n, G.ne, G.nt, p(G.eu), p(G.ev), p(G.L), p(G.m), p(s.LRc), p(s.bec), p(s.tec), p(G.adjp), p(G.adj), p(G.adje), p(s.par), p(s.pe), p(A), p(s.al),
                           ctypes.c_double(T0), ctypes.c_double(T1), ctypes.c_int64(int(moves)), ctypes.c_uint64(seed), len(t), ctypes.c_double(dt), p(t), p(s.bt), p(st))
        s.A = wrap(A); s.A[s.par < 0] = 0
        if moves: s.acc, s.flood = st
        return s.E

    def tail(s): return float(tail_t(torch.tensor(s.G.m), torch.tensor(s.G.mom)))

    def c(s): return CFAC * (s.E + s.tail())

    def g(s, th): return M.gamma0(th, s.tab)

    def dg(s, th): h = 1e-7; a = np.abs(th); return (s.g(np.minimum(a + h, P60 / 2)) - s.g(np.maximum(a - h, 0))) / (np.minimum(a + h, P60 / 2) - np.maximum(a - h, 0)) * np.sign(th)

    def relax(s, maxiter=200):
        """node positions at fixed tree and fixed lattice row field (updated by the outer loop); exact gradient: flux through the potential lambda"""
        G = s.G; par, pe = s.par, s.pe; i, e, row, psi = G.rowdir(s.al, s.A, par, pe); P0 = G.P.copy(); Tt = torch.tensor(G.T.astype(np.int64)); b = np.interp(0, [0], [0])
        dep = np.zeros(G.n, int); order = topo(par); rowt = torch.tensor(row); it, jt = torch.tensor(i), torch.tensor(par[i].astype(np.int64)); btab = s.bt; dt = s.tab[1]
        e1 = nr(np.cross(P0, nr(np.array([0.31, -0.52, 0.79])))); e2 = np.cross(P0, e1); hs = np.sqrt(G.m)[:, None]
        def f(x, want=True):
            x = x.reshape(-1, 2); Pn = nr(P0 + hs * (x[:, :1] * e1 + x[:, 1:] * e2)); xt = torch.tensor(x, requires_grad=True)
            Pt = torch.tensor(P0) + torch.tensor(hs) * (xt[:, :1] * torch.tensor(e1) + xt[:, 1:] * torch.tensor(e2)); Pt = Pt / Pt.norm(dim=-1, keepdim=True)
            m, mom = cells(Pt, Tt, G.n); a, bb, c = Pt[Tt[:, 0]], Pt[Tt[:, 1]], Pt[Tt[:, 2]]; ar = (a * torch.linalg.cross(bb, c)).sum(-1)
            mm = m.detach().numpy(); A = mm.copy()
            for lv in order: np.add.at(A, par[lv], A[lv])
            A = wrap(A); th = A[i]; d = Pt[jt] - Pt[it]; Ln = 2 * torch.arcsin(d.norm(dim=-1) / 2); Xm = Pt[jt] + Pt[it]; Xm = Xm / Xm.norm(dim=-1, keepdim=True)
            nn = torch.linalg.cross(Xm, d / d.norm(dim=-1, keepdim=True)); rw = rowt - (rowt * Xm).sum(-1, keepdim=True) * Xm; rw = rw / rw.norm(dim=-1, keepdim=True)
            an = torch.atan2((torch.linalg.cross(rw, nn) * Xm).sum(-1), (rw * nn).sum(-1)); an = an - P60 * torch.round(an.detach() / P60); w1 = torch.cos(an) + torch.sqrt(torch.sin(an) ** 2 + 1e-8) / S3 - 1
            g = s.g(th); bv = np.interp(np.abs(th), dt * np.arange(len(btab)), btab); fac = 1 + torch.tensor(bv) * w1; En = (Ln * torch.tensor(g) * fac).sum() + tail_t(m, mom)
            bad = (0.05 - ar / torch.tensor(ar0)).clamp_min(0); pen = (bad ** 2).sum() * 1e-2; tot = En + pen
            # flux gradient: lambda_i = sum over the path to the root of dcost/dA
            dA = np.zeros(G.n); dbt = (np.interp(np.minimum(np.abs(th) + 1e-6, P60 / 2), dt * np.arange(len(btab)), btab) - bv) / 1e-6 * np.sign(th)
            dA[i] = (Ln.detach().numpy()) * (s.dg(th) * fac.detach().numpy() + g * dbt * w1.detach().numpy()); lam = dA.copy()
            for lv in reversed(order): lam[lv] += lam[par[lv]]
            (tot + (torch.tensor(lam) * m).sum()).backward(); return float(tot), xt.grad.numpy().ravel().copy(), Pn
        a, bb, c = G.P[G.T[:, 0]], G.P[G.T[:, 1]], G.P[G.T[:, 2]]; ar0 = (a * np.cross(bb, c)).sum(-1)
        r = minimize(lambda x: f(x)[:2], np.zeros(2 * G.n), jac=True, method="L-BFGS-B", bounds=[(-0.35, 0.35)] * (2 * G.n), options=dict(maxiter=maxiter, maxcor=20, ftol=1e-10, gtol=1e-9))
        s.gradcheck = f; Pn = f(r.x)[2]; al_old, X_old, C_old, fr_old = s.al, G.X, G.C, G.fr; G.P = Pn; G.geom()
        # keep the lattice field: re-express the angle of triangle 0 in the new frame; the rest follows from the tree
        v = transport(rot(fr_old, C_old, al_old), C_old, G.C); s.al = sang(G.fr, v, G.C); s.evaluate(); return r

    def evaluate(s): return s.anneal(1e-30, 1e-30, 0, 0)


def rot(fr, C, a): return fr * np.cos(a)[:, None] + np.cross(C, fr) * np.sin(a)[:, None]


def topo(par):
    """levels, leaves first: lists of nodes such that all children are treated before their parent"""
    n = len(par); dep = np.full(n, -1); dep[par < 0] = 0
    while (dep < 0).any(): k = (dep < 0) & (dep[par] >= 0); dep[k] = dep[par[k]] + 1
    return [np.nonzero(dep == d)[0] for d in range(dep.max(), 0, -1)]


def start_tree(G, kind, V, rng):
    import heapq
    n = G.n; d = np.full(n, np.inf); par = np.full(n, -1, np.int32); pe = np.full(n, -1, np.int32); h = []; owner = np.full(n, -1)
    roots = [int(np.argmax(G.P @ v)) for v in V] if kind == "ico" else [int(rng.integers(n))]; noise = 0.0 if kind == "ico" else 1.0
    for k, r in enumerate(roots): d[r] = 0; owner[r] = k; heapq.heappush(h, (0.0, r))
    while h:
        x, i = heapq.heappop(h)
        if x > d[i]: continue
        for k in range(G.adjp[i], G.adjp[i + 1]):
            j, e = G.adj[k], G.adje[k]; y = x + G.L[e] * (1 + noise * rng.random())
            if y < d[j] - 1e-9: d[j] = y; par[j] = i; pe[j] = e; owner[j] = owner[i]; heapq.heappush(h, (y, int(j)))
    comp = {0}
    while len(comp) < len(roots):                       # join the basins through boundary edges (re-rooting the attached tree)
        for e in rng.permutation(G.ne):
            a, b = G.eu[e], G.ev[e]
            if (owner[a] in comp) != (owner[b] in comp):
                if owner[a] in comp: a, b = b, a
                comp.add(owner[a]); x, np_, ne_ = a, b, e
                while x >= 0: ox, oe = par[x], pe[x]; par[x], pe[x] = np_, ne_; np_, ne_, x = x, oe, ox
                break
    return par, pe


def refine(s, V=None):
    """midpoint refinement; the walls are kept (split in two), the new nodes hang on one of their two ends"""
    G = s.G; n = G.n; mid = n + np.arange(G.ne); P = np.concatenate([G.P, nr(G.P[G.eu] + G.P[G.ev])]); T = G.T; m = mid[G.te]
    Tn = np.concatenate([np.stack([T[:, 0], m[:, 0], m[:, 2]], 1), np.stack([m[:, 0], T[:, 1], m[:, 1]], 1), np.stack([m[:, 2], m[:, 1], T[:, 2]], 1), m])
    H = Tri(P, Tn); par = np.full(H.n, -1, np.int32); i = np.nonzero(s.par >= 0)[0]; par[i] = mid[s.pe[i]]; par[mid[s.pe[i]]] = s.par[i]; free = np.setdiff1d(mid, mid[s.pe[i]]); par[free] = G.eu[free - n]
    key = {(int(a), int(b)): k for k, (a, b) in enumerate(zip(H.eu, H.ev))}; pe = np.array([key[(min(a, b), max(a, b))] if b >= 0 else -1 for a, b in zip(range(H.n), par)], np.int32)
    v = rot(G.fr, G.C, s.al); par_t = np.tile(np.arange(G.nt), 4); al = sang(H.fr, transport(v[par_t], G.C[par_t], H.C), H.C); return Pat(H, par, pe, al)


def stats(s):
    i = np.nonzero(s.par >= 0)[0]; e = s.pe[i]; th = np.abs(s.A[i]); L = s.G.L[e]; _, _, _, psi = s.G.rowdir(s.al, s.A, s.par, s.pe); g = M.gamma0(th, s.tab) * L
    net = s.G.m.copy(); np.add.at(net, s.par[i], s.A[i]); np.add.at(net, i, -s.A[i]); q = np.round(net / P60).astype(int)
    b = [0, 1, 2, 4, 8, 12, 16, 20, 25, 30.1]; share = [float(g[(np.degrees(th) >= b[k]) & (np.degrees(th) < b[k + 1])].sum() / g.sum()) for k in range(len(b) - 1)]
    return dict(burgers=float((L * th).sum()), wbar=float(s.E / g.sum()), mean_psi=float(np.degrees((np.abs(wrap(psi)) * g).sum() / g.sum())), charges={int(k): int((q == k).sum()) for k in np.unique(q) if k}, cost_share_by_theta=[round(x, 3) for x in share])


def put(key, rec):
    import fcntl
    with open(os.path.join(DATA, ".pattern.lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX); d = json.load(open(OUT)) if os.path.exists(OUT) else {}; d[key] = rec; json.dump(d, open(OUT, "w"), indent=1)


def other_mesh(kind, n, seed):
    """meshes without icosahedral symmetry: rnd (random points relaxed for the log energy), oct (octahedral geodesic mesh, frequency from n)"""
    from scipy.spatial import ConvexHull
    if kind == "oct":
        f = int(round(math.sqrt((n - 2) / 4))); P = np.array([(i, j, k) for i in range(-f, f + 1) for j in range(-f, f + 1) for k in range(-f, f + 1) if abs(i) + abs(j) + abs(k) == f], float); P = nr(np.sign(P) * np.sin(np.abs(P) / f * math.pi / 2) if True else P)
    else: P = nr(np.random.default_rng(1000 + seed).normal(size=(n, 3)))
    if kind == "rnd":
        def f(x):
            Y = x.reshape(-1, 3); r = np.linalg.norm(Y, axis=1, keepdims=True); X = Y / r; D2 = np.maximum(2 - 2 * X @ X.T, 1e-12); np.fill_diagonal(D2, 1.0); W = 1 / D2; np.fill_diagonal(W, 0); g = -(W.sum(1)[:, None] * X - W @ X); g -= (g * X).sum(1, keepdims=True) * X
            return -0.25 * np.log(D2).sum(), (g / r).ravel()
        P = nr(minimize(f, P.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=600)).x.reshape(-1, 3))
    Q = np.linalg.qr(np.random.default_rng(seed).normal(size=(3, 3)))[0]; P = P @ Q; T = ConvexHull(P).simplices.copy(); fl = (np.cross(P[T[:, 1]] - P[T[:, 0]], P[T[:, 2]] - P[T[:, 0]]) * P[T].sum(1)).sum(1) < 0; T[fl] = T[fl][:, [0, 2, 1]]
    return P, T, None


def run(kind, f0, nlev, seed, sweeps=20000, Tfac=1.0):
    t0 = time.time(); rng = np.random.default_rng(seed); P, T, V = other_mesh(kind, 10 * f0 * f0 + 2, seed) if kind in ("rnd", "oct") else M.geodesic(f0); G = Tri(P, T.astype(np.int32)); par, pe = start_tree(G, kind, V, rng); tag = os.environ.get("TAG", "")
    al = np.zeros(G.nt); s = Pat(G, par, pe, al); hist = []
    # initial lattice angle: best global rotation
    s.evaluate(); best = min(((s.__setattr__("al", s.al * 0 + a) or s.evaluate()), a) for a in np.linspace(0, P60, 25)[:-1]); s.al = s.al * 0 + best[1]; s.evaluate()
    for lev in range(nlev):
        f = f0 * 2 ** lev; h = float(np.sqrt(4 * math.pi / G.n)); scale = CD * h ** 3 * math.log(1 / h ** 2); Tf = Tfac if lev == 0 else 0.4
        for cyc in range(3 if f < 48 else 2):
            s.anneal(Tf * scale * (1 if cyc == 0 else 0.15), 1e-3 * scale, sweeps * min(1, 24 / f) * G.n * (1 if cyc == 0 else 0.3), seed * 100 + 10 * lev + cyc); c1 = s.c()
            for _ in range(3): s.relax(150)
            c2 = s.c(); st = stats(s); print(f"{kind} seed {seed} f={f} cyc {cyc}: walls {CFAC*s.E:.5f} + tail {CFAC*s.tail():.5f}: c = {c1:.5f} -> relaxed {c2:.5f}; wbar {st['wbar']:.4f} psi {st['mean_psi']:.2f} "
                  f"charges {st['charges']}  acc {s.acc} flood/acc {s.flood/max(s.acc,1):.1f} ({time.time()-t0:.0f}s)", flush=True)
        rec = dict(kind=kind, f=f, seed=seed, c=c2, walls=CFAC * s.E, tail=CFAC * s.tail(), sweeps=sweeps, Tfac=Tfac, secs=round(time.time() - t0), **st); put(f"{kind}_f0{f0}_f{f}_s{seed}{tag}", rec)
        np.savez_compressed(os.path.join(DATA, f"pattern_{kind}_f0{f0}_f{f}_s{seed}{tag}.npz"), P=s.G.P, T=s.G.T, par=s.par, pe=s.pe, al=s.al, A=s.A)
        if lev < nlev - 1: s = refine(s); G = s.G; s.evaluate(); print(f"   refined: c = {s.c():.5f}", flush=True)
    return s


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "run": run(a[1], int(a[2]), int(a[3]), int(a[4]), float(a[5]) if len(a) > 5 else 20000, float(a[6]) if len(a) > 6 else 1.0)
    else:
        for k, r in sorted(json.load(open(OUT)).items(), key=lambda t: t[1]["c"]): print(f"{k:28s} c {r['c']:.5f} walls {r['walls']:.5f} tail {r['tail']:.5f} wbar {r['wbar']:.4f} psi {r['mean_psi']:.2f} charges {r['charges']}")
