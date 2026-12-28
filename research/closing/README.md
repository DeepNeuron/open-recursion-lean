# Paper I.3 · Closing the chain

[Manuscript](Paper-I.3.tex) · [Bound](../../math/OpenRecursionMath/LoopBound.lean) · [Orientation](../../math/OpenRecursionMath/LoopHolonomy.lean) · [Attacks](attack.py)

## What closure changes

Use n ≥ 3 pages with disjoint sign pairs Sᵢ and Pᵢ. Page i is a constant
plus arbitrary real pair terms on (Sᵢ, Sᵢ₊₁, Pᵢ), with cyclic subscripts.
Assign the total coefficient within Sᵢ to the preceding page, so
the first coefficient on page i vanishes. Zero padding is allowed.
The total is bounded in [−1,1] on the closed ring. For each sign let m
be the sum of squared incident coefficients. Set L = Σ √m, V = Σ m / 2
and M = max m. Assume V > 0 when forming the score ρ = 4M/V².

- The XOR of the changes in the first sign gives the orientation bit.
  A sector return lifts to a closed walk exactly when this bit is zero.
  Three antiferromagnetic bonds exhibit a false extremum if it is omitted.
- Let dᵢ be the largest absolute change in page i under simultaneous
  reversal of its input pair and δ = min dᵢ. Let Rᵢ be the maximum
  absolute open value at that cut, preserving the constant. Then
  L + 3nδ/400 ≤ 3Rᵢ ≤ 3(1+dᵢ). The loads are always the closed loads.
- At n ≥ 400, ρ ≥ 16/9. Strict inequality holds if n > 400 and δ > 0.
  A smaller score requires δ > 0 and an opening gap Rᵢ − 1 > nδ/400
  at every cut. The general problem for 3 ≤ n < 400 remains open.
- For arbitrary real multiples of (aᵢ+bᵢ)(aᵢ₊₁−bᵢ₊₁)/4, the floor
  is 4(n−1)²/n² or higher. At n = 3, unit weights give 16/9 and opening
  doubles the maximum absolute value. The example uses six active signs.

## Lean audit

All declarations are under OpenRecursion.Math.Loop. The input coordinates
follow Paper I.2. Positions 0 through 14 hold the lexicographic pair
coefficients, position 15 holds the constant and 16 and 17 are auxiliary.
The formal lists also admit lengths one and two. Interpret them as
physical cycle loads only at n ≥ 3, since two pages could repeat
between-pair edges at smaller lengths.

| Modules | Checks |
| --- | --- |
| LoopReserve, LoopFlat, LoopPrice | Reuse the Paper I–I.2 support proofs. Check a stronger 147/50 local fee when a site meets the weight condition. |
| LoopPage, LoopCut | Match the two sides of a site, split the saving, bound reversal and repair a free endpoint. |
| LoopChain, LoopBound | Propagate along an open path with joined end fees, rotate the cut and derive the coefficient bound and strictness. |
| LoopHolonomy, LoopWitness | Prove the exact lifting criterion, odd twist and three-gate equality example. |
| LoopGates | Prove the weighted path and deletion inequalities from Pack and Caps for every deleted path. |

The manuscript supplies the identification with uniform flip moments,
canonical redistribution of the pair edges and the general reduction
from signed gates to Pack and Caps. The concrete witness uses the actual
walk and coefficient definitions in Lean. Finite checks use native_decide
and trust Lean.ofReduceBool, in addition to propext, Classical.choice
and Quot.sound.

## Replay from the repository root

```sh
bash scripts/check.sh math
OPENBLAS_NUM_THREADS=1 python3 research/closing/attack.py
cd research/closing
pdflatex -halt-on-error Paper-I.3.tex
pdflatex -halt-on-error Paper-I.3.tex
```

Lean is pinned to 4.19.0. The Python run used NumPy 2.3.5 and SciPy
1.17.0. See [recorded output](attack.log). The independent finite grids
use exact integer comparisons and optimally recentered widths. The LP
uses four actual states, fixes each possible start up to global reversal
and imposes the bound only on returns. Each of eight starts per length
uses five objectives, the last four guided by a regularized gradient of L.
The numerical values can vary with solver tie-breaking. Neither the
finite grids nor the LP certify all real coefficients. Gate lists and
grid assignments overlap, so the counts are reported separately.

OpenAI Codex assisted with mathematics, implementation, formalization,
tests and drafting. Independent human review and priority assessment
remain open.
