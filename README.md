# The next-order term of the logarithmic energy on the sphere is of the order √N

## Result

Let `V*_N` be the minimal logarithmic energy of `N` points on the unit sphere `S² ⊂ ℝ³`, the
quantity in Smale's seventh problem [5], and let `A_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N` be
the three-term Brauchart–Hardin–Saff expression [4]. We prove that the limit

```
C_1 = lim_{N → ∞} (V*_N − A_N) / √N
```

exists and is positive. In other words,
`V*_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N + C_1 √N + o(√N)` with `C_1 > 0`. Before, the fourth term
was only known to lie between the orders `N^{1/3}` and `N^{2/3}` [2].

The proof has two parts. First, `D_N = V*_N − A_N` satisfies `c √N − C ≤ D_N ≤ C √N` for every
`N ≥ 2`, with constants `c, C > 0`; the first paper of this series [3] had shown
`D_N / log N → ∞`, assuming the numerical certificate of Chandler [1]. For the lower bound, the disclination charge in a cap is a
multiple of `π/3` while its area varies continuously, and this forces strain on the Delaunay
triangulation. The upper bound is a construction in which the dislocations condense into low-angle
walls at all dyadic scales. Second, the limit exists: a minimiser with `N` points gives a finite
*pattern* of grain boundaries, and every pattern is realised with `M` points, for all large `M`, at
nearly the same cost.

The proof is formalised in Lean 4 and has no hypothesis. Its only numerical input is the per-box
gain inequality of our previous paper [2], which is proved box by box in Lean. Appendix A of the
paper lists, for every definition and result, the Lean files and declarations that formalise it.

## Building

Requirements: Lean `v4.32.0` (pinned in `lean/lean-toolchain`, installed by `elan`) and Mathlib
at commit `81a5d257c8e410db227a6665ed08f64fea08e997` (pinned in `lean/lake-manifest.json`).
There are no other dependencies.

```sh
cd lean
lake exe cache get              # download the compiled Mathlib
lake build                      # compile the project
lake env lean Proof/Axioms.lean # print the axioms of the main theorem
```

`lake build` compiles everything except Mathlib from source: 18,283 modules, namely 328 modules of
this paper, 14,204 modules of our previous paper [2] (14,131 of them for the per-box inequality,
most of them generated) and 3,751 modules of Chandler's development [1]. The per-box modules make the
build long: for [2] it took about 980 CPU-hours, and a single module can need about 10 GB of memory.
`LEAN_NUM_THREADS=k lake build` keeps at most about `k` modules running at once. Choose `k` so
that `10 GB · k` fits in memory. Interrupting the build is safe: `lake build` resumes where it
stopped.

Our own build of this repository, on 2026-12-24, ended with
`Build completed successfully (26938 jobs)`; the jobs include the Mathlib modules. It did not start
from an empty directory: for the modules of [1] and [2] it reused the compiled files of our build of
[2] from source, which is recorded in the file `VERIFY.md` of that repository. Lake reuses such files
only if the sources match.

The main theorem is

```lean
theorem Paper3.theorem_1 : Theorem_1
```

in `lean/Proof/Main.lean`. It combines the two-sided bound `Paper3.twoSidedBounds`
(`lean/Proof/TwoSided.lean`) with eight statements on fields in the plane, minimisers and patterns, which are proved in
`lean/SqrtLimit/`. `lake env lean Proof/Axioms.lean` prints the axioms of the main theorem, of the
lower and the upper bound, of the two-sided bound and of the per-box inequality. Each of them depends
only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. No file uses
`sorry`, `native_decide` or a new `axiom`.

## Sources

- `lean/problem.lean`: the statement. It defines `V*_N` and `A_N`, word for word as in [2], and
  states `Theorem_1`. It imports only Mathlib.
- `lean/Proof/`: the proof of `Theorem_1` (`Main.lean`), the two-sided bound (`TwoSided.lean`), the
  link between the definitions of `problem.lean` and those used in the proof (`Bridge.lean`), and
  the axiom check (`Axioms.lean`).
- `lean/SqrtLower/`: the lower bound `D_N ≥ c √N − C` (`Final.lean`). `TheoremL.lean` bounds the strain
  of the triangulation from below, and `Assembly.lean` turns strain into energy with the results
  of [2].
- `lean/SqrtUpper/`: the upper bound `D_N ≤ C √N` (`Final.lean`), by an explicit construction. `W/`
  contains the low-angle walls, `A/` the atlas of grains and walls, and the other subdirectories the
  energy criterion and the cells.
- `lean/SqrtLimit/`: the existence of the limit. `StatementsPlane.lean` and `Statements.lean` define
  blocks and patterns and state the eight main steps, `Assembly.lean` derives `Theorem_1` from
  them, and the files `Node*.lean` prove them, with details in the subdirectories.
- `lean/Foundations/`, `lean/HullGeometry/`, `lean/UpperBound/`, `lean/LowerBound/` and
  `lean/PerBoxGainProof/`: the Lean development of our previous paper [2], copied verbatim from its
  repository at commit `3db88da4`. Its `README.md` describes these directories.
- `lean/ChandlerLibrary/`: the files of Chandler's Lean development [1] that the proof imports,
  directly or indirectly, copied verbatim (Apache License 2.0; see `lean/ChandlerLibrary/LICENSE`
  and `lean/ChandlerLibrary/CITATION.cff`). They include part of his `sector-replay` library, with
  the LeanCert license in `lean/ChandlerLibrary/sector-replay/LEAN_CERT_LICENSE`.
- `FROZEN.sha256`: the SHA-256 of every file copied from [1] and [2]. `sha256sum -c FROZEN.sha256`
  checks them.
- `Python/`: the programs that compute the approximation `C_1 ≈ 0.104`, with their results. This value
  is only a numerical estimate: it is not proved, and the Lean proof does not use it. See
  `Python/README.md`.
- Our original work: everything outside `lean/ChandlerLibrary/`.

## Notes and references

- In Lean, `V*_N` counts each unordered pair once; Chandler's energy counts ordered pairs and
  equals `2 V*_N`.
- Theorem 1 does not assume Chandler's numerical certificate. Every numerical fact about his boxes
  that the proof uses is checked in Lean.
- The formula for `C_1` as an infimum over patterns and the corollary on the structure of minimisers
  (Corollaries 6.2.1 and 6.3.1 of the paper) are not formalised.
- The Lake package is named `paper2`, like the package of [2], so that compiled files of [2] can be
  reused.

1. J. Chandler, *Spherical logarithmic energy is at least the Brauchart–Hardin–Saff prediction
   minus a constant*, preprint with Lean formalisation, 2026.
   doi:[10.5281/zenodo.24700039](https://doi.org/10.5281/zenodo.24700039),
   <https://github.com/xttglobal/spherical-log-energy>.
2. C.-E. Lee, Power-law bounds for the next-order term of the logarithmic energy on the sphere,
   preprint with Lean formalisation, 2026.
   <https://github.com/BennyNTHU/Power-law-bounds-for-the-next-order-logarithmic-energy-on-the-sphere>.
3. C.-E. Lee, On the Rakhmanov–Saff–Zhou conjecture for the logarithmic energy on the sphere,
   preprint with Lean formalisation, 2026.
   <https://github.com/BennyNTHU/On-the-Rakhmanov-Saff-Zhou-conjecture-for-the-logarithmic-energy-on-the-sphere>.
4. J. S. Brauchart, D. P. Hardin and E. B. Saff, The next-order term for optimal Riesz and
   logarithmic energy asymptotics on the sphere, *Contemp. Math.* 578 (2012), 31–61.
5. S. Smale, Mathematical problems for the next century, *Math. Intelligencer* 20 (1998), 7–15.
