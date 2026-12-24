# Numerical value of C_1

These programs compute the approximation `C_1 ≈ 0.104` of the limit in Theorem 1 (Section 6.2 of the paper).
**Everything here is numerical.** Nothing in this directory is a proof, and the Lean proof does not use it.

The method has three steps.

1. **Energy of a straight boundary** between two triangular crystals, as a function of the misorientation θ and the
   inclination ψ: `wall_energy.py`.
2. **Best pattern of boundaries on the sphere.** `C_1` is `0.262519 = (√3/(8π))^{1/2}` times the infimum of the energies of patterns.
   The patterns are trees that collect the curvature of the sphere; they are optimised by simulated annealing and by moving their nodes:
   `wall_pattern.py` (with `wall_tree.py`, `wall_tree.c`). `constant.py` extrapolates to infinitely fine meshes, and
   `wall_quadrature.py` computes the energy of a pattern in a second way.
3. **Test with points.** A pattern is turned into an explicit configuration of `N` points (`sphere_build.py`), which is relaxed
   (`sphere_relax.py`, with `sphere_fast.py`, `sphere_direct.py`). `sphere_fixed.py` compares the coefficient of `√N` with step 2.

| result | value |
|---|---|
| best explicit pattern (`results/wall_pattern.json`) | 0.1051 |
| the same pattern, second computation (`results/wall_quadrature.json`) | 0.1050 |
| extrapolation to fine meshes (`results/constant.json`), nine sequences | 0.1037 to 0.1056 |
| adopted value | 0.104 |
| coefficient of `√N` of explicit configurations, compared with step 2 | 1 to 3 % larger |

What the value rests on: the boundary energies are energies of relaxed configurations, so they can only be too large; the value 0.104
is an extrapolation; that no better pattern exists is supported by independent searches, which agree within about 1.5 %, but not proved.

## Running

Python 3 with `numpy` and `scipy`; step 2 also needs `torch` (CPU) and `gcc`; steps 1 and 3 need `cupy` and an NVIDIA GPU
(used: 24 GB). Run the programs in this directory.

```sh
python constant.py                                              # the value from the stored patterns, a few seconds
python wall_quadrature.py patterns/pattern_free_f07_f112_s6.npz # second computation for the best pattern
python wall_pattern.py run free 7 2 99 20000 3                  # a new search, coarse meshes only, about a minute
python wall_pattern.py run free 7 5 6 20000 3                   # the best pattern, about an hour
python wall_energy.py table                                     # the boundary energies
python sphere_fast.py check                                     # fast summation against the direct sum
python sphere_relax.py run test tree:free_f03_f3_s31:51842:0.7 0 0   # points from a pattern, half a minute
python sphere_fixed.py                                          # comparison of step 3
```

The programs add their results to the files in `results/`.

`results/wall_energy_table.json` is the table used in step 2. It was made by hand from `results/wall_energy.json`; its field `note` says how.

Not included, because of their size: the final positions of the points (up to `N = 1597582`) and all patterns except the best one and
the coarse ones used in step 3. Entries of `results/sphere_relax.json` whose `start` begins with `md3c` used an older starting
pattern that is not included either; one of them is the value for `N = 99539` in the paper. The values of the paper for
`N = 12800` come from an earlier run that is not listed.
