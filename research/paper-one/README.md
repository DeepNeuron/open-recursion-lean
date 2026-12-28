# Paper I · Sharp influence bounds and stability for six-sign pair quadratics

[Manuscript](Paper-I.tex) · [Lean entry point](../../math/OpenRecursionMath/SixPaper.lean) · [Independent replay](independent.py)

Take a real constant and all fifteen pair coefficients on six uniform signs.
Assume the polynomial lies in [−1,1] at every input. Let V be variance, M
the maximum squared half-difference influence in expectation, and L the
sum of the six square roots of influences.

| Result in OpenRecursion.Math.Six | Statement |
| --- | --- |
| sum_roots, root_equality | L ≤ 3, with equality precisely on the signed triangle orbit |
| bound, equality, exactly_960 | For V > 0, ρ = 4M/V² ≥ 16/9 with exactly 960 optimizers in that same orbit |
| stable | Euclidean distance in all 16 coordinates to this orbit is at most 12(3 − L) |
| score_stable | If V > 0 and ρ ≤ (16/9)(1 + ε) with ε ≥ 0, distance is at most 36(1 − 1/√(1 + ε)) |
| sharp_rate | For 0 < a ≤ 1, aT + (1 − a) forces distance at least 1 − a with L = 3a and ρ = 16/(9a²) |

The rate is sharp in order. The best constant remains open. There are no
linear terms, no claim for arbitrary dimension, and no priority claim.

## Reproduction

From the repository root in a clean checkout with the pinned Lean toolchain,
run `bash scripts/check.sh math`. Allow several minutes for the four certificate
modules. Use a clean build after editing any included text files. To build
the six-page manuscript, run `pdflatex Paper-I.tex` twice from this directory.

The final declarations have no coverage or moment hypothesis. Their
printed axiom lists are `propext`, `Classical.choice`, `Lean.ofReduceBool`
and `Quot.sound`. The finite evaluations use `native_decide` and trust
Lean's compiler and runtime. The claim does not extend to a kernel-only
replay. Python, NumPy, SymPy, the original authors' traversal and the
generator need not be trusted for the formal theorem.

## How to audit the proof

1. **Model.** SixModel fixes the 15 edges in lexicographic order and the
   offset last. SixPhysical proves that the 64 half-space inequalities
   are equivalent to pointwise boundedness and derives the moments from
   Walsh. SixTriangle identifies the polynomial and the group action.
2. **Coverage.** SixCone proves the support invariant for a cone cut.
   SixMasks proves the bitset lookup sound. SixVerify checks the initial
   inverse, active constraints, direction covers and positive endpoint
   alignments. SixCheckA through SixCheckD replay the 26 certificates.
   SixOrbit and SixMain transport local improvement to the whole box.
3. **Rigidity.** SixBounds checks the 17/6 upper bound away from the triangle
   among the representatives. SixCount checks 960 images via witness
   words, closure, distinct fingerprints and a 9/16 overlap cap.
4. **Quantitative estimates.** SixDual and SixStability apply the support
   theorem twice to get a linear full-vector bound, even with isolated
   sites. SixMain converts to the normalized score. SixSharpness supplies
   an obstruction to a smaller order. SixPaper assembles the results.
5. **Negative controls.** The PaperOneChecks section of SixPaper.lean
   changes a basis, endpoint, endpoint count and center and tests support
   inclusion across the highest mask bit.

## Certificate format

The files under math/OpenRecursionMath/SixData use zero-based indices.
The sixteen coordinates of each row or direction are stored as one decimal
integer with byte j equal to coordinate j plus 128, least significant byte
first. Each cone file has two initial lines giving 16 inward normals and 16
dual directions. Each intermediate line is one extra normal followed by
new directions on its boundary. Insert new directions first, retaining
the feasible old directions in order. The last line gives one destination
tag per final direction. Tag k selects seed k mod 26. The base-13 digits
of the quotient encode one plus a generator index, acted on from most to
least significant in the generated words. SixModel.walk caps decoding at
32 digits. Soundness uses the decoded endpoint, regardless of encoding.

The first 5 generators swap adjacent sites, the next 6 change individual
input signs, and the last negates the output. tight.txt lists 960 tags.
Row i of moves.txt contains 12 indices into this list, one per generator.

## Optional second calculation

Run from the repository root with Python 3.12 and SymPy 1.14.

```sh
python research/paper-one/independent.py > /tmp/six-independent.log
diff -u research/paper-one/independent.log /tmp/six-independent.log
```

This implementation uses the prior 26 proposed representatives and compares
the supplied counts only after recomputing them. It fixes the opposite
antipodal coordinate, constructs the left-nullspace equations on
nonnegative slacks, enumerates minimal positive circuits, and follows
rational steps to the next contact. It imports neither the original
traversal nor the certificate generator. Its census is 323,112 vertices
and 7,623,648 undirected edges. The complete census and the slightly tighter
√8 gap check are independent diagnostics. Lean proves coverage and counts
the 960 equality cases directly.

To regenerate the hints, add NumPy 2.x and run
`python research/paper-one/generate.py`. This separate program imports
the earlier six.py for the edge and row conventions and primitive reduction.
It rewrites SixData. Compare the resulting files with Git before rebuilding.

Draft and code prepared with OpenAI Codex assistance. The independent
replay is an alternative algorithm, not external human peer review.
