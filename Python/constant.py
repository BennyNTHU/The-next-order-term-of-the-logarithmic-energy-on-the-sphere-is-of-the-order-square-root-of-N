"""The value of C_1 from the patterns in results/wall_pattern.json.  Numerical, not a proof.
Prints (1) all sequences of refined patterns; (2) the extrapolation to infinitely fine meshes, c_f = c_inf + x tail_f (the tail uses an unrelaxed cell;
the same relative gain x at every scale makes the error proportional to the tail); (3) for the best pattern, how the energy is distributed over
the angles and how it changes with gamma.   Usage: constant.py"""
import json, math, os, numpy as np
import wall_pattern as Q, wall_tree as M
d = json.load(open(os.path.join(M.RES, "wall_pattern.json"))); ch = {}
for k, r in d.items():
    if r["f"] / int(k.split("_f0")[1].split("_")[0]) >= 1: ch.setdefault((r["kind"], int(k.split("_f0")[1].split("_")[0]), r["seed"], k.endswith("_long")), []).append(r)
print("chain: f: c (tail) ...   extrapolations from the last two / three meshes"); lims = []
for key, rs in sorted(((k, v) for k, v in ch.items() if len(v) > 1), key=str):
    rs = sorted(rs, key=lambda r: r["f"]); t = np.array([r["tail"] for r in rs]); c = np.array([r["c"] for r in rs]); e2 = c[-1] - (c[-2] - c[-1]) / (t[-2] - t[-1]) * t[-1]; e3 = np.polyfit(t[-3:], c[-3:], 1)[1]; x = (c[-2] - c[-1]) / (t[-2] - t[-1])
    print(key, " ".join(f"{r['f']}:{r['c']:.5f}({r['tail']:.4f})" for r in rs), f"-> {e2:.5f} {e3:.5f} slope {x:.3f}")
    if rs[-1]["f"] >= 40: lims += [(key[0], rs[-1]["f"], e2, e3, x)]
E = np.array([[a[2], a[3]] for a in lims]); print("extrapolated: mean", E.mean(0).round(5), "std", E.std(0).round(5), "min", E.min().round(5), "max", E.max().round(5), " mean slope", np.mean([a[4] for a in lims]).round(3))
best = min(d, key=lambda k: d[k]["c"]); print("best explicit pattern:", best, d[best]["c"]); z = M.load_pattern(os.path.join(M.DATA, f"pattern_{best}.npz")); G = Q.Tri(z["P"], z["T"]); i = np.nonzero(z["par"] >= 0)[0]; Le = G.L[z["pe"][i]]; th = np.abs(z["A"][i]); tab = M.a_table(); g = M.gamma0(th, tab); deg = np.degrees(th)
print("cost shares by angle (walls):"); b = [0, .1, .3, 1, 2, 4, 8, 12, 16, 20, 25, 30.1]
for lo, hi in zip(b, b[1:]): s = (deg >= lo) & (deg < hi); print(f"   {lo:5.1f}-{hi:5.1f} deg: length {Le[s].sum():7.3f}  cost share {(g*Le)[s].sum()/(g*Le).sum():.3f}")
W = Q.CFAC * (g * Le).sum(); B = float((th * Le).sum()); print(f"walls {W:.5f}  Burgers length {B:.3f} (minimum G(0) of the 12-point transport about 4.84)")
sm = lambda x: Q.CFAC * M.CD * (th * Le * x).sum()
print("dc for: a(theta) + 0.003 below 5 deg:", round(sm((deg < 5) * 0.003), 6), "| gamma -1% at 5-12 deg:", round(-0.01 * Q.CFAC * (g * Le)[(deg >= 5) & (deg < 12)].sum(), 6), "| gamma -3% above 12 deg:", round(-0.03 * Q.CFAC * (g * Le)[deg >= 12].sum(), 6), "| b = 0 (no inclination):", round(W - d[best]["walls"], 6))
json.dump(dict(best=best, c_explicit=d[best]["c"], extrapolated=E.tolist(), mean=float(E.mean()), std=float(E.std())), open(os.path.join(M.RES, "constant.json"), "w"), indent=1)
