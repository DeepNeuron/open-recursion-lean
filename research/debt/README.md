# Paper I.4 · Boundary debt, short cycles and the geometry of irreducible frustration

[Manuscript](Paper-I.4.tex) · [Coupling](../../math/OpenRecursionMath/DebtCycle.lean) · [Length bound](../../math/OpenRecursionMath/DebtShort.lean) · [Tests](attack.log)

## Scope

Use the cycle in [Paper I.3](../closing) with n ≥ 3 pages. The input
and output sign pairs on a page are disjoint. The two private signs are
unique to that page. Combine each repeated edge and place it on the
preceding page. Assume the total value, including a constant, lies in
[−1,1]. Write M for the largest squared row norm, V > 0 for the sum of
squared coefficients over unordered edges, and ρ = 4M/V².

- X is the squared coefficient sum on links between adjacent shared
  pairs. At n ≥ 4, X ≤ √(2M). If those are the only interactions,
  the sharp floor is 2. This remains true with disjoint private bonds.
  Sharpness allows zero entries.
- Y counts the squared coefficients between private and shared signs.
  At n ≥ 3, Y ≤ √(2M). A pure spoke system therefore has floor 2.
- A violation of 16/9 requires X/V < 2√2/3 and Y/V < 2√2/3 wherever
  the respective tests apply. These are separate constraints. The
  stronger private margin bound is X ≤ √(2M)(1−Γ), with Γ defined in
  Section 4 of the manuscript.
- For arbitrary real pages the sufficient length drops from 400 to
  280. A strict violation requires the maximum absolute open value to
  exceed 1 + nδ/280 at **every** cut, with δ > 0 as in Paper I.3.
  General mixed cycles of lengths 3–279 remain open.

## What Lean verifies

The new theorems live in OpenRecursion.Math.Debt. All files below are
under math/OpenRecursionMath.

| Files | Verification |
| --- | --- |
| DebtSampling, DebtLink | Uniform resampling, preservation of two independent neighboring pairs, signed permutation at the remaining link and its exact payment |
| DebtFields, DebtCycle | Four-sign average, response to the two experiments, cross energy estimate and score floor |
| DebtPrivate, DebtSpokes | Even and odd layouts, private extrema, necessary residual energy, additional private bonds, complementary spoke bound and share test |
| DebtReserve, DebtShort | Local integer checks, exceptional orbit, full closed-walk result and necessary opening cost |
| DebtExamples | Four-page padded controls at 2 and 16/9 |

The even layout has k responders and k independent pairs plus an unused
dummy index. The odd layout has k responders and k+1 uniform pairs
whose outer endpoints are coupled. The condition Apart fails at k=1
on an odd cycle. The three-pair gate from I.3 disproves the extension
to that case. The existing four-sign average lemma in Interference
is reused, and its two-sign absolute-value identity is now public.

The new layout proofs take actual row, link and private coefficients
or fields with explicit caps. The manuscript gives the indexing of
physical ring edges into these layouts, the identification of the caps
and total variance, and the Fourier interpretation. The unrestricted
length result uses the same list, coefficient score and physical walk
as I.3. LoopFlat, LoopPrice, LoopPage and LoopChain generalize the
clipping proof and propagate the stronger marked-site allowance. The
original long_ring and open_budget conclusions remain available.
The coupling, energy and margin theorems use only propext,
Classical.choice and Quot.sound. The finite certificate and example
proofs additionally use native_decide and trust Lean.ofReduceBool.

## Reproduction

From the repository root, with the pinned Lean 4.19.0 toolchain and
Python with NumPy 2.3.5 and SciPy 1.17.0 for the optional searches,

```sh
bash scripts/check.sh math
OPENBLAS_NUM_THREADS=1 python3 -B research/debt/attack.py
python3 -B research/debt/controls.py
cd research/debt
pdflatex -halt-on-error Paper-I.4.tex
pdflatex -halt-on-error Paper-I.4.tex
```

[attack.py](attack.py) scores 1,118,208 fully signed cross matrices
on rings of three to five pairs by direct sign enumeration. It also
checks a max-plus oracle on 16 cubes and tests the private margin
on 576 integer rings. The full-page search uses 96 objectives and
iteratively adds differences of maximizing and minimizing sign rows
as width constraints. Floating-point search results and cut counts may
vary by solver. It found 2 at lengths 4, 5 and 6, missing known 16/9
examples, so the observed minima are upper bounds on the true infima.

[controls.py](controls.py) replays those missed examples, checks the
sharp cross example and independently counts the local exceptions.
The sole exception is zero-based index 1 in moving/center.txt. See
[controls.log](controls.log). No search output is an input to Lean.

OpenAI Codex assisted with the mathematics, proofs, code, tests and
drafting. Human review and priority assessment are pending.
