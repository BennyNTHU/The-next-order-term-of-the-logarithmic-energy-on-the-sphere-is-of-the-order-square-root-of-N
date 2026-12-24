"""Step 3: test of the boundary energies with explicit configurations.  Numerical, not a proof.
For a fixed pattern the relaxed energies at several N (no annealing: annealed points may leave the pattern) are fitted by Delta = w sqrt N + e N, and w is
compared with the value 0.262519 * (energy of the pattern).  There is no fitted constant in the comparison.   Usage: sphere_fixed.py"""
import json, math, os, numpy as np
RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results"); D = json.load(open(os.path.join(RES, "sphere_relax.json"))); P = json.load(open(os.path.join(RES, "wall_pattern.json"))); by = {}
def pat(r):
    s = r["start"]
    if s.startswith("tree:"): return s.split(":")[1]
    if s.startswith("file:"): k = os.path.basename(s)[2:-4]; return pat(D[k]) if k in D and D[k]["steps"] == 0 else None
for k, r in D.items():
    f = pat(r) if r["steps"] == 0 else None
    if f: q = by.setdefault(f, {}); q[r["N"]] = min(q.get(r["N"], 1e9), r["Delta"])
for f, rs in sorted(by.items()):
    w0 = P[f]["walls"]; Na = np.array(sorted(rs), float); da = np.array([rs[int(n)] for n in Na]); print(f"{f}: predicted w = {w0:.5f};  " + "  ".join(f"{int(n)}: {x:.3f} ({x/w0/math.sqrt(n):.3f} w sqrtN)" for n, x in zip(Na, da)))
    for lo in (9e4, 1.9e5):
        m = Na > lo; N, d = Na[m], da[m]
        if len(N) >= 3: A = np.stack([np.sqrt(N), N], 1) / d[:, None]; c, *_ = np.linalg.lstsq(A, np.ones(len(N)), rcond=None); print(f"     N > {lo:.0e} ({len(N)} sizes): w = {c[0]:.5f} (w/pred {c[0]/w0:.3f}), e = {c[1]:.2e};  rms {100*np.sqrt(np.mean((A@c-1)**2)):.2f} %")
