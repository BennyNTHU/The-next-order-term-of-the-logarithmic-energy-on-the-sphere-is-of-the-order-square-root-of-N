"""Step 2, check: the energy of a pattern computed in a second way.  Numerical, not a proof.
Every triangle is a grain; its lattice is parallel-transported from the centre; gamma(theta(x), psi(x)) is integrated over ALL edges with Gauss points
(no tree, no tail).  Below the mesh every triangle is split into 9, with the lattice transported to the centres of the parts, and the sum over the
depths is extrapolated with the last ratio.   Usage: wall_quadrature.py patterns/FILE.npz [depth]"""
import json, math, os, sys, numpy as np
import wall_pattern as Q, wall_tree as M
def split3(P, T):
    A, B, C = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]; k = 3; G = {(i, j): Q.nr((k - i - j) * A + i * B + j * C) for i in range(4) for j in range(4 - i)}; out = []
    for i in range(3):
        for j in range(3 - i):
            out.append(np.stack([G[i, j], G[i + 1, j], G[i, j + 1]], 1))
            if i + j < 2: out.append(np.stack([G[i + 1, j], G[i + 1, j + 1], G[i, j + 1]], 1))
    return np.concatenate(out)                                    # (9 nt, 3, 3), blocks of nt per child
def cost(X3, dirs, tab, bt, ng=4):
    """X3 (nt,3,3) corners; dirs lattice direction at the centres"""
    nt = len(X3); cen = Q.nr(X3.sum(1)); a = X3.reshape(-1, 3); b = np.roll(X3, -1, 1).reshape(-1, 3); t = np.repeat(np.arange(nt), 3); mid = Q.nr(a + b); key = np.round(mid * 2 ** 26).astype(np.int64); h = (key[:, 0] * 73856093) ^ (key[:, 1] * 19349663) ^ (key[:, 2] * 83492791)
    o = np.lexsort((key[:, 2], key[:, 1], key[:, 0])); m1, m2 = o[0::2], o[1::2]; assert np.abs(mid[m1] - mid[m2]).max() < 1e-6; E = 0.0; xg, wg = np.polynomial.legendre.leggauss(ng); L = 2 * np.arcsin(np.linalg.norm(a[m1] - b[m1], axis=1) / 2); dt = tab[1]; stat = 0.0
    for x, w in zip((xg + 1) / 2, wg / 2):
        s = np.sin(L); X = Q.nr(a[m1] * (np.sin((1 - x) * L) / s)[:, None] + b[m1] * (np.sin(x * L) / s)[:, None]); N = Q.nr(np.cross(X, b[m1] - a[m1])); p1 = Q.sang(Q.transport(dirs[t[m1]], cen[t[m1]], X), N, X); p2 = Q.sang(Q.transport(dirs[t[m2]], cen[t[m2]], X), N, X)
        th = Q.wrap(p1 - p2); psi = np.abs(Q.wrap(p2 + th / 2)); g = M.gamma0(th, tab) * (1 + np.interp(np.abs(th), dt * np.arange(len(bt)), bt) * (np.cos(psi) + np.sin(psi) / Q.S3 - 1)); E += w * (g * L).sum()
    return E
if __name__ == "__main__":
    z = M.load_pattern(sys.argv[1]); P, T, al = z["P"], z["T"], z["al"]; depth = int(sys.argv[2]) if len(sys.argv) > 2 else 2; G = Q.Tri(P, T); tab = M.a_table(); bt = Q.btable(); d = Q.rot(G.fr, G.C, al); X = P[T]; cen = G.C; out = []
    for k in range(depth + 1):
        if k: Y = split3(X.reshape(-1, 3), np.arange(3 * len(X)).reshape(-1, 3)); c2 = Q.nr(Y.sum(1)); d = Q.transport(np.tile(d, (9, 1)), np.tile(cen, (9, 1)), c2); X, cen = Y, c2
        out.append(Q.CFAC * cost(X, d, tab, bt)); print(f"depth {k}: {len(X)} grains, c = {out[-1]:.5f}", flush=True)
    i = np.diff(out); r = i[-1] / i[-2] if len(i) > 1 else 0.36; lim = out[-1] + i[-1] * r / (1 - r); s = Q.Pat(G, z["par"], z["pe"], al); s.evaluate()
    print(f"increments {np.round(i,5)}, ratio {r:.3f}; extrapolated c = {lim:.5f};  tree functional: {s.c():.5f} (walls {Q.CFAC*s.E:.5f} tail {Q.CFAC*s.tail():.5f})")
    f = os.path.join(M.RES, "wall_quadrature.json"); D = json.load(open(f)) if os.path.exists(f) else {}; D[os.path.basename(sys.argv[1])] = dict(depths=out, c_quadrature=lim, c_tree=s.c()); json.dump(D, open(f, "w"), indent=1)
