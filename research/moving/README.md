# Paper I.2 · Moving separators, frustrated chains and the failure of local pricing

[Manuscript](Paper-I.2.tex) · [Chain theorem](../../math/OpenRecursionMath/MoveChain.lean) · [Examples](../../math/OpenRecursionMath/MoveExamples.lean)

## Claim

Take any finite nonempty path of pages. Each uses a left pair, a right
pair and a private pair. Glue the right pair of each page to the left
pair of the next, with no other identifications. Missing variables are
allowed by zero padding. Each page has arbitrary real pair coefficients
and a constant. The entire sum must lie in [−1,1]. There are no linear terms.

For each internal cut let R⁺, R⁻ be the two conditional half-ranges of the
suffix, given the product of the shared signs. Put T = Σ |R⁺ − R⁻| / 2.
Write m for the vector of squared incident row norms, with any repeated
shared edge summed before squaring. Set V = Σ m / 2 and M = max m.

- Σ √m + T/10 ≤ 3.
- For V > 0 the score 4M/V² ≥ 16/(3 − T/10)² ≥ 16/9. Positive T makes the floor strict.
- A triangle attains 16/9. The coefficient 1/10 is a certified lower bound on the available penalty. Its optimum is unknown here.

The bridge in Section 2 defeats a zero price. Reversing the two sectors
also defeats any fixed pair of signed prices. Prices based on incident
energy work simultaneously at both interfaces. The theorem leaves
intersecting separators, cycles, branching and general bounded polynomials open.

## Proof map

Run `bash scripts/check.sh math` from the repository root with Lean and mathlib
4.19.0. All new declarations live under `OpenRecursion.Math.Move`.

- MoveCone, MoveMasks, MoveVerify and MoveModel specialize the previous checker to 18 coordinates. MoveOrbit, MoveSupport, MoveCheck0–11 and MoveChecked give the finite linear support theorem. The last batch supplies the certificate controls in math/Examples.lean.
- MoveFee and MoveRows verify integer upper rounding and the two quadratic inequalities used to price a row. MoveFace transports Paper I.1 through a zero tilt. MoveSlice and MoveQuadrant justify the sign cuts. MoveLocal proves the simultaneous price inequality for all real pages.
- MovePort and MovePage combine shared loads and convert a pointwise envelope to a page estimate. MovePath identifies conditional output sets with exactly attainable values for actual shared bits. MoveChain proves the bound by induction on the path and gives the coefficient score. MoveExamples proves the sharp endpoint, the failure at zero price and the explicit active example.
- Page coordinates 0–14 are the edges in lexicographic order, 15 is constant, and 16–17 are auxiliary tilts ignored by the physical value. The local site order is incoming, outgoing, private, two signs each. MoveChain.nodes counts the incoming pair once, then private and outgoing pairs in order. The score is formalized directly in incident weights. The general Walsh identification is given in Section 2 of the manuscript and separately tested by moments.py.

The main proof uses native_decide. Its axiom audit includes Lean.ofReduceBool,
propext, Classical.choice and Quot.sound. The compiler and runtime are trusted.
No solver, census, or external proof hypothesis is supplied to no_escape.

## Replay

The Python work is optional. From this directory in a clean checkout, use
Python 3.12, NumPy 2.3, SciPy 1.17 and SymPy 1.14.

```sh
python -B attack.py
python -B moments.py
python -B discover.py
python -B stage.py
python -B batch.py
git diff --exit-code -- ../../math/OpenRecursionMath
```

The last two generators rewrite tracked Lean and data files. Rebuild
from clean outputs if included text changes. The discovery script
traverses neighbors from the pure private edge and skips representatives
whose private edge vanishes. Its output is checked against center.txt,
whose rows are 18 integer coordinates and a positive denominator.
The checker rescales to 80313433200. MoveData/points.txt stores the
rescaled integers offset by this denominator. The batches use the
Paper I.1 format with 18 offset bytes per vector and 638 seeds.
Destination tags encode up to 24 base-12 generator digits.
The count of 511,802 symmetry images is only a discovery diagnostic.

The separate grid and LP in attack.py use no cone data. The grid
enumerates every nonzero ternary assignment on a central five-sign
page and two outer gates with variable spokes. Scores use optimal
centering and scaling. The LP uses four actual states per separator
and recomputes both extrema by dynamic programming. LP tie-breaking
can change reported numerical optima. See [attack.log](attack.log).
The [moment replay](moments.log) covers the active example and 98
other paths, half with exact cancellation on every repeated edge.

OpenAI Codex assisted with mathematics, programs, formalization, testing
and drafting. The computational checks are distinct implementations.
Human review and priority assessment remain open.
