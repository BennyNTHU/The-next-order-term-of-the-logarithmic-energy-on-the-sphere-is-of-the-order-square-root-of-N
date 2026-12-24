"""Step 2, tools: a pattern of grain boundaries as a tree that collects the curvature of the sphere.  Numerical, not a proof.

Mesh with 10 f^2 + 2 nodes on the unit sphere; node i carries the curvature of its cell; a spanning tree of the edges carries it to the sinks.
The boundary along an edge has the misorientation dist(flux, 60 Z), and the cost is sum_e L_e gamma(theta_e, 0).  The sinks are not prescribed:
they are the nodes at which the flux passes a multiple of 60 degrees.  Below the mesh the curvature of a cell of size h is collected by a
self-similar continuation of the tree, with cost U(h) (the "tail"), computed from the same problem on a flat hexagonal cell (`flat`).
The constant is c = CFAC * (cost + tail), CFAC = (sqrt3/(8 pi))^(1/2) = 0.262519.  The annealing is in wall_tree.c, compiled on first use with gcc.
Usage: wall_tree.py flat K logh2 [seeds] [sweeps]        (the other commands, basin and sphere, are searches without inclination and relaxation)"""
import ctypes, json, math, os, subprocess, sys, tempfile, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "patterns"); RES = os.path.join(HERE, "results"); OUT = os.path.join(RES, "wall_tree.json")
CD = 1 / (8 * math.sqrt(3) * math.pi); P60 = math.pi / 3; CFAC = math.sqrt(math.sqrt(3) / (8 * math.pi)); S3 = math.sqrt(3)
_lib = None


def lib():
    global _lib
    if _lib is None:
        so = os.path.join(os.environ.get("P3TMP", tempfile.gettempdir()), "libwalltree.so"); src = os.path.join(HERE, "wall_tree.c")
        if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
            subprocess.check_call(["gcc", "-O3", "-march=native", "-ffast-math", "-shared", "-fPIC", "-o", so, src, "-lm"])
        _lib = ctypes.CDLL(so); _lib.anneal.restype = ctypes.c_double; _lib.gfun.restype = ctypes.c_double
    return _lib


def ptr(a): return a.ctypes.data_as(ctypes.c_void_p)


# gamma(theta, 0) = c_d theta (log 1/theta + a(theta)); knots (deg, a) from wall_energy.py (sym0)
KNOTS = json.load(open(os.path.join(RES, "wall_energy_table.json")))


def a_table(shift=0.0, n=4096):
    th = np.linspace(0, P60 / 2 * 1.0001, n); k = np.array(KNOTS["knots"])
    return np.ascontiguousarray(np.interp(th, np.radians(k[:, 0]), k[:, 1]) + shift), th[1] - th[0]


def gamma0(th, tab=None):
    t, d = tab or a_table(); th = np.abs(th); n = len(t)
    return np.where(th > 1e-15, CD * th * (np.log(1 / np.maximum(th, 1e-300)) + np.interp(th, d * np.arange(n), t)), 0.0)


def load_pattern(fn):
    z = np.load(fn); return {k: z[k].astype(float if z[k].dtype.kind == "f" else z[k].dtype) for k in z.files}


def geodesic(f):
    """class-I mesh: nodes, triangles (ccw outward)"""
    t = (1 + math.sqrt(5)) / 2
    V = np.array([[-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0], [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t], [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]], float)
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]
    P, T = [], []; idx = {}
    def node(p):
        p = p / np.linalg.norm(p); k = tuple(np.round(p, 9) + 0.0)
        if k not in idx: idx[k] = len(P); P.append(p)
        return idx[k]
    w = math.acos(V[0] @ V[11])
    def sl(p, q, s): c = np.clip(p @ q, -1, 1); a = math.acos(c); return p if a < 1e-14 else (math.sin((1 - s) * a) * p + math.sin(s * a) * q) / math.sin(a)
    for a, b, c in F:
        if np.cross(V[b] - V[a], V[c] - V[a]) @ V[a] < 0: b, c = c, b
        A, B, C = V[a], V[b], V[c]; G = {}
        for i in range(f + 1):
            for j in range(f + 1 - i):
                k = f - i - j                        # average of the three "slerp" constructions: nearly equal areas, full symmetry
                p = np.zeros(3)
                for (X, x), (Y, y), (Z, z) in (((A, k), (B, i), (C, j)), ((B, i), (C, j), (A, k)), ((C, j), (A, k), (B, i))):
                    if x == f: p = p + X; continue
                    s = (f - x) / f; q1, q2 = sl(X, Y, s), sl(X, Z, s); p = p + sl(q1, q2, z / (y + z))
                G[i, j] = node(p)
        for i in range(f):
            for j in range(f - i):
                T.append((G[i, j], G[i + 1, j], G[i, j + 1]))
                if i + j < f - 1: T.append((G[i + 1, j], G[i + 1, j + 1], G[i, j + 1]))
    P = np.array(P); T = np.array(T); assert len(P) == 10 * f * f + 2 and len(T) == 20 * f * f
    return P, T, V


def tri_area(a, b, c):
    n = (a * np.cross(b, c)).sum(-1); return 2 * np.arctan2(n, 1 + (a * b).sum(-1) + (b * c).sum(-1) + (c * a).sum(-1))


class Graph:
    def __init__(s, P, eu, ev, el, m, hcell):
        s.P, s.eu, s.ev, s.el, s.m, s.hcell = P, eu.astype(np.int32), ev.astype(np.int32), el.astype(float), m.astype(float).copy(), hcell
        n = len(P); a = np.concatenate([eu, ev]); b = np.concatenate([ev, eu]); o = np.argsort(a, kind="stable")
        s.adj = b[o].astype(np.int32); s.adjp = np.searchsorted(a[o], np.arange(n + 1)).astype(np.int32); s.adjl = np.concatenate([el, el])[o]

    def bfs(s, root, rng=None, noise=0.0):
        """shortest-path tree (Dijkstra with optional multiplicative noise on the lengths)"""
        import heapq
        n = len(s.P); d = np.full(n, np.inf); par = np.full(n, -1, np.int32); pl = np.zeros(n); roots = np.atleast_1d(root)
        h = []
        for r in roots: d[r] = 0; heapq.heappush(h, (0.0, int(r)))
        while h:
            x, i = heapq.heappop(h)
            if x > d[i]: continue
            for k in range(s.adjp[i], s.adjp[i + 1]):
                j = s.adj[k]; y = x + s.adjl[k] * (1 + noise * (rng.random() if rng is not None else 0))
                if y < d[j] - 1e-12: d[j] = y; par[j] = i; pl[j] = s.adjl[k]; heapq.heappush(h, (y, int(j)))
        return par, pl

    def anneal(s, par, pl, T0, T1, nmoves, seed, tab):
        t, dt = tab; A = np.zeros(len(s.P)); par = np.ascontiguousarray(par, np.int32).copy(); pl = np.ascontiguousarray(pl, float).copy()
        L = lib(); L.set_adj(ptr(s.adjp), ptr(s.adj))
        E = L.anneal(len(s.P), len(s.eu), ptr(s.eu), ptr(s.ev), ptr(s.el), ptr(s.m), ptr(par), ptr(pl), ptr(A), ctypes.c_double(T0), ctypes.c_double(T1),
                     ctypes.c_int64(int(nmoves)), ctypes.c_uint64(seed), len(t), ctypes.c_double(dt), ptr(t))
        return E, par, pl, A


def sphere_graph(f):
    P, T, V = geodesic(f); ar = tri_area(P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]); m = np.zeros(len(P))
    for k in range(3): np.add.at(m, T[:, k], ar / 3)
    e = np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1); e = np.unique(e, axis=0)
    el = 2 * np.arcsin(np.linalg.norm(P[e[:, 0]] - P[e[:, 1]], axis=1) / 2)
    return Graph(P, e[:, 0], e[:, 1], el, m, np.sqrt(m * 2 / S3)), T, V


def basin_graph(f):
    G, T, V = sphere_graph(f); D = G.P @ V.T; v0 = 0; best = D.max(1); inb = D[:, v0] > best - 1e-9; share = 1.0 / (D > best[:, None] - 1e-9).sum(1)
    idx = np.nonzero(inb)[0]; new = -np.ones(len(G.P), int); new[idx] = np.arange(len(idx)); m = (G.m * share)[idx]
    k = inb[G.eu] & inb[G.ev]
    # an edge on the basin boundary is shared; it is kept with full length (never cheaper than the true one)
    B = Graph(G.P[idx], new[G.eu[k]], new[G.ev[k]], G.el[k], m, G.hcell[idx]); B.share = share[idx]
    return B, int(new[np.argmax(D[:, v0])]), abs(m.sum() - P60)


def flat_graph(k, h):
    """hexagonal Voronoi cell (superlattice k a1, k a2) of the origin in the triangular lattice of spacing h; boundary nodes shared"""
    a1 = np.array([1.0, 0]); a2 = np.array([0.5, S3 / 2]); r = np.arange(-2 * k, 2 * k + 1); I, J = np.meshgrid(r, r, indexing="ij")
    X = I.ravel()[:, None] * a1 + J.ravel()[:, None] * a2
    S = np.array([[0, 0]] + [(i * a1 + j * a2) * k for i, j in ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))])
    D = ((X[:, None] - S[None]) ** 2).sum(-1); b = D.min(1); inb = D[:, 0] < b + 1e-9; X = X[inb]; share = 1 / (D[inb] < b[inb, None] + 1e-9).sum(1)
    from scipy.spatial import cKDTree
    pr = cKDTree(X).query_pairs(1.01, output_type="ndarray"); n = len(X); assert abs(share.sum() - k * k) < 1e-6
    G = Graph(X * h, pr[:, 0], pr[:, 1], np.full(len(pr), h), share * S3 / 2 * h * h, np.full(n, h)); return G, int(np.argmin((X ** 2).sum(1)))


# tail of one node cell: U(h) = c_d h^3 (sqrt3/2) (u0 + u1 log(1/h^2)), from `flat`
def tail(G, u0, u1): h = G.hcell; share = getattr(G, "share", 1.0); return float((CD * h ** 3 * S3 / 2 * (u0 + u1 * np.log(1 / h ** 2)) * share).sum())


def solve(G, root, seed, sweeps, T0, tab, start="tree", T1fac=1e-3):
    rng = np.random.default_rng(seed); par, pl = G.bfs(root, rng, noise=0.8 if seed else 0.0)
    return G.anneal(par, pl, T0, T0 * T1fac, sweeps * len(G.P), seed + 1, tab)


def put(key, rec):
    import fcntl
    with open(os.path.join(DATA, ".pattern.lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX); d = json.load(open(OUT)) if os.path.exists(OUT) else {}
        if key not in d or rec["E"] < d[key]["E"]: d[key] = rec; json.dump(d, open(OUT, "w"), indent=1); return True
    return False


def main():
    a = sys.argv[1:]; tab = a_table(float(os.environ.get("ASHIFT", 0))); t0 = time.time(); tag = os.environ.get("TAG", "")
    if a[0] == "flat":
        k = int(a[1]); h = math.exp(-float(a[2]) / 2); G, root = flat_graph(k, h); S = int(a[3]) if len(a) > 3 else 4; sw = float(a[4]) if len(a) > 4 else 20000
        Es = []
        for s in range(S):
            scale = CD * h ** 3 * (float(a[2]))          # typical cost of one node
            E, par, pl, A = solve(G, root, s, sw, 1.0 * scale, tab); Es.append(E / (CD * h ** 3 * S3 / 2)); 
            if put(f"flat_k{k}_l{a[2]}{tag}", dict(E=Es[-1], k=k, logh2=float(a[2]))): pass
        print(f"flat k={k} log(1/h^2)={a[2]}: e_k = E/(c_d h^3 sqrt3/2): {np.round(sorted(Es),4)}  ({time.time()-t0:.0f}s)", flush=True)
    else:
        f = int(a[1]); seeds = [int(x) for x in a[2].split("-")] if len(a) > 2 else [0]; seeds = range(seeds[0], seeds[-1] + 1)
        sw = float(a[3]) if len(a) > 3 else 20000; Tf = float(a[4]) if len(a) > 4 else 1.0
        if a[0] == "basin": G, root, err = basin_graph(f); mult = 12
        else: (G, T, V), mult = sphere_graph(f), 1; root = 0
        h = float(np.mean(G.hcell)); scale = CD * h ** 3 * math.log(1 / h ** 2)
        for s in seeds:
            E, par, pl, A = solve(G, root, s, sw, Tf * scale, tab); c = mult * E * CFAC; th = np.abs(A)
            rec = dict(E=E, f=f, c_trunc=c, seed=s, sweeps=sw, T0fac=Tf, burgers=float(mult * (pl * th).sum()), maxth=float(np.degrees(th.max())), secs=round(time.time() - t0, 1))
            new = put(f"{a[0]}_f{f}{tag}", rec)
            if new: np.savez_compressed(os.path.join(DATA, f"tree_{a[0]}_f{f}{tag}.npz"), par=par, plen=pl, A=A)
            print(f"{a[0]} f={f} seed {s}: c_trunc = {c:.6f}  Burgers length {rec['burgers']:.4f}  max theta {rec['maxth']:.2f}  ({time.time()-t0:.0f}s){' *' if new else ''}", flush=True)


if __name__ == "__main__": main()
