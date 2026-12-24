"""Step 3: configurations of N points with small energy.  Numerical, not a proof.
Langevin annealing (single precision, optional) followed by L-BFGS in double precision.  Delta = V - A_N is an upper bound for D_N.
Usage: sphere_relax.py run NAME START T0 STEPS [seed] [maxit]     (continues from states/ck_NAME.npz if it exists)
  START: tree:PATTERN:N:0.7 (points built from patterns/pattern_PATTERN.npz by sphere_build.py), ico:h (10 h^2 + 2 points), rand:N,
         split:FILE.npy (points and midpoints of the edges), file:FILE.npy
       sphere_relax.py table | verify NAME ...     (verify: direct sum)
Results in results/sphere_relax.json, final states in states/X_NAME.npy.  Environment: DT (time step of the annealing times N, default 0.5).
Example, without annealing: sphere_relax.py run test tree:free_f03_f3_s31:51842:0.7 0 0"""
import json, math, os, sys, time
import numpy as np
import cupy as cp
from sphere_fast import Fast
from sphere_direct import icosadeltahedral, defects

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "states"); os.makedirs(DATA, exist_ok=True); OUT = os.path.join(HERE, "results", "sphere_relax.json")
nrm = lambda X: X / cp.linalg.norm(X, axis=1, keepdims=True)
proj = lambda X, V: V - cp.sum(V * X, 1, keepdims=True) * X


def start(spec, seed):
    k, _, v = spec.partition(":")
    if k == "ico": return icosadeltahedral(int(v))
    if k == "file": return np.load(v)
    if k == "rand": return np.random.default_rng([24, int(v), seed]).standard_normal((int(v), 3))
    if k == "split":
        from scipy.spatial import ConvexHull
        X = np.load(v); T = ConvexHull(X).simplices; e = np.unique(np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [0, 2]]]), 1), axis=0); return np.concatenate([X, X[e[:, 0]] + X[e[:, 1]]])
    if k == "tree":                                            # tree:PATTERN:N:WELD, sphere_build.py
        import sphere_build as B
        f, N, w = v.split(":"); return B.build(os.path.join(HERE, "patterns", f"pattern_{f}.npz"), {"f3": 5, "f4": 4, "f5": 3, "f6": 3, "f7": 3, "f8": 3}.get(f.split("_")[2], 2), int(N), seed, weld=float(w))
    raise ValueError(spec)


def lbfgs(X, F, gtol, maxit, M=12, log=250, rel=2e-4):
    N = len(X); cap = 0.25 / math.sqrt(N); g = F.grad(X); S, Y, RH = [], [], []; t0 = time.time(); hist = [(0, F.delta(X), float(cp.max(cp.linalg.norm(g, axis=1))))]; it = 0
    while it < maxit:
        gm = float(cp.max(cp.linalg.norm(g, axis=1)))
        if gm <= gtol: break
        q = g.copy(); al = []
        for s, y, r in zip(reversed(S), reversed(Y), reversed(RH)): a = r * float(cp.vdot(s, q)); al.append(a); q -= a * y
        q *= float(cp.vdot(S[-1], Y[-1]) / cp.vdot(Y[-1], Y[-1])) if S else 1e-2 * cap / gm
        for s, y, r, a in zip(S, Y, RH, reversed(al)): q += (a - r * float(cp.vdot(y, q))) * s
        d = proj(X, -q); d0 = float(cp.vdot(g, d))
        if d0 >= 0: S, Y, RH = [], [], []; d = -g * (1e-2 * cap / gm); d0 = float(cp.vdot(g, d))
        a = min(1.0, cap / float(cp.max(cp.linalg.norm(d, axis=1))))
        for _ in range(8):
            Xn = nrm(X + a * d); gn = F.grad(Xn); d1 = float(cp.vdot(gn, proj(Xn, d)))
            if abs(d1) <= 0.9 * abs(d0) or d1 < 0: break
            a = a * d0 / (d0 - d1)
        s = proj(Xn, Xn - X); y = gn - proj(Xn, g); sy = float(cp.vdot(s, y))
        if sy > 1e-30:
            S.append(s); Y.append(y); RH.append(1 / sy)
            if len(S) > M: S.pop(0); Y.pop(0); RH.pop(0)
        else: S, Y, RH = [], [], []
        X, g = Xn, gn; it += 1
        if it % log == 0:
            hist.append((it, F.delta(X), gm)); print(f"    lbfgs {it}: Delta {hist[-1][1]:.4f} max|g| {gm:.2e} ({time.time()-t0:.0f}s)", flush=True)
            if len(hist) > 2 and hist[-3][1] - hist[-1][1] < rel * abs(hist[-1][1]): break
    return X, it, float(cp.max(cp.linalg.norm(g, axis=1))), hist


def put(key, rec):
    d = json.load(open(OUT)) if os.path.exists(OUT) else {}; d[key] = rec; json.dump(d, open(OUT + ".tmp", "w"), indent=1); os.replace(OUT + ".tmp", OUT)


def run(name, spec, T0, steps, seed=0, maxit=8000):
    ck = os.path.join(DATA, f"ck_{name}.npz"); t0 = time.time(); used = 0.0; k0 = 0
    if os.path.exists(ck): z = np.load(ck); X = cp.asarray(z["X"]); k0 = int(z["k"]); used = float(z["used"]); print(f"{name}: resumed at step {k0}", flush=True)
    else: X = nrm(cp.asarray(start(spec, seed), cp.float64))
    N = len(X)
    if steps > k0:
        F = Fast(N, 32, verbose=True); dt = float(os.environ.get("DT", 0.5)) / N; rs = cp.random.RandomState(seed * 1000003 + k0); CK = max(20000, steps // 20); tck = time.time()
        for k in range(k0, steps):
            T = T0 * (1 - k / steps); X = nrm(X - dt * F.grad(X) + math.sqrt(2 * T * dt) * proj(X, rs.standard_normal(X.shape, dtype=cp.float32).astype(cp.float64)))
            if (k + 1) % CK == 0: used += time.time() - tck; tck = time.time(); np.savez(ck, X=cp.asnumpy(X), k=k + 1, used=used); print(f"  {name} step {k+1}/{steps} T {T:.5f} ({used:.0f}s, {F.nrebuild} lists)", flush=True)
        del F; cp.get_default_memory_pool().free_all_blocks()
    F = Fast(N, 64, verbose=True); tq = time.time(); X, it, gm, hist = lbfgs(X, F, 1e-6, maxit); D = F.delta(X); Xh = cp.asnumpy(X); np.save(os.path.join(DATA, f"X_{name}.npy"), Xh); df = defects(Xh)
    slope = (hist[-2][1] - hist[-1][1]) / hist[-1][1] if len(hist) > 1 else 0
    rec = dict(N=N, start=spec, dtN=float(os.environ.get("DT", 0.5)), T0=T0, steps=steps, seed=seed, Delta=D, Delta_over_sqrtN=D / math.sqrt(N), iters64=it, maxg=gm, last_rel_decrease_per_250=slope, defects=df, gpu_seconds=round(used + time.time() - tq), hist=hist[:: max(1, len(hist) // 12)])
    put(name, rec); print(f"{name}: N {N} Delta {D:.4f} Delta/sqrtN {D/math.sqrt(N):.5f} it {it} max|g| {gm:.1e} last decrease {slope:.1e} n5 {df['n5']} n7 {df['n7']} clusters {df['clusters']}  GPU {rec['gpu_seconds']}s", flush=True)
    if os.path.exists(ck): os.remove(ck)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "run": run(a[1], a[2], float(a[3]), int(float(a[4])), int(a[5]) if len(a) > 5 else 0, int(a[6]) if len(a) > 6 else 8000)
    elif a[0] == "verify":                                                   # direct O(N^2) FP64 energy (sphere_direct.py) of the listed states
        import sphere_direct as R
        d = json.load(open(OUT))
        for k in a[1:]:
            t = time.time(); X = nrm(cp.asarray(np.load(os.path.join(DATA, f"X_{k}.npy")))); v = R.energy(X) - R.A_N(len(X)); d[k]["Delta_direct"] = v; print(f"{k}: N {len(X)} fast {d[k]['Delta']:.6f} direct {v:.6f} diff {d[k]['Delta']-v:.1e} ({time.time()-t:.0f}s)", flush=True)
        json.dump(d, open(OUT, "w"), indent=1)
    else:
        for k, r in sorted(json.load(open(OUT)).items(), key=lambda t: (t[1]["N"], t[1]["Delta"])): print(f"{k:26s} {r['N']:8d} {r['Delta']:10.4f} {r['Delta_over_sqrtN']:.5f} T0 {r['T0']} n {r['steps']:.0e} |g| {r['maxg']:.1e} last {r['last_rel_decrease_per_250']:.1e} n5 {r['defects']['n5']} {r['gpu_seconds']}s {r['start']}")
