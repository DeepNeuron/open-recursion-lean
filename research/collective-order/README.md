# Connected order on seven and eight signs

Can a connected pair interaction beat 16/9? We found no such example.
We can exclude it for every connected signed-transitive interaction at
these two sizes, and near every embedded six-sign extremizer even with
arbitrarily many extra signs. The unrestricted asymmetric problem is open
in this analysis.

| Number of signs | Sharp signed-transitive score | Largest normalized energy | Witness |
| --- | ---: | ---: | --- |
| 7 | 864/343 | 49/108 | Circulant weights −4, −1, 2 at distances 1, 2, 3 |
| 8 | 2 | 1/2 | Two magnitudes, with signed permutations in [replay.py](replay.py) |

These are computer-assisted results. The enumeration and the geometry
relating it to the [Lean inequalities](../../math/OpenRecursionMath/Collective.lean)
are described below.

## Score and participation

Use independent uniform signs and F = c + ∑_{i<j} wᵢⱼ xᵢ xⱼ. The support
graph contains exactly the nonzero pairs. Write S = ∑ wᵢⱼ² > 0,
Dᵢ = ∑_{j≠i} wᵢⱼ² and D = max Dᵢ. The constant is free, so optimize it by
centering the range. Let R = (max F − min F)/2. Orthogonality gives
variance S/R² and peak half-difference influence D/R² after normalization.
The score is ρ = 4 D R²/S². In the proofs take |F| ≤ 1 and use the
normalized score 4D/S². All energies and projections there refer to
the normalized coefficients.

Since ∑ Dᵢ = 2S, a win requires S > 9/(2n). In a transitive system
all Dᵢ coincide and ρ = 8/(n S). A single connected component can have
an arbitrarily weak link. We also report

    cut = n min_U ∑_{i∈U, j∉U} wᵢⱼ² / S

over nonempty proper sets. This is positive exactly for connected
support, and at most 2 by considering singleton cuts.

## Signed symmetry reduction

Call a system signed-transitive when its site permutations preserving
the pair part up to switches of individual signs and an optional overall
negation act transitively. For each permutation g there are bits sᵢ and
b with w_{g(i)g(j)} = (−1)^(sᵢ+sⱼ+b) wᵢⱼ. This permits anisotropy and
frustration. It is stronger than equal loads.

For connected nonbipartite support, the switches are unique modulo
simultaneous reversal and b is unique. Indeed the ratio of two lifts
would have sᵢ+sⱼ=b on every edge. An odd cycle forces b=0 and connectivity
forces every sᵢ to agree. Thus compositions must respect the group laws
up to a uniform input flip. The bipartite case needs a separate check.
Seven sites cannot be connected, bipartite and transitive, since the two
parts would have equal size. On eight sites the 4-by-4 bipartite bound
from [Interference](../../math/OpenRecursionMath/Interference.lean) gives
ρ ≥ 2. Flipping one part centers the pair range at zero.

### Permutation groups and lifts

On seven sites a transitive group contains a seven-cycle by the
orbit-stabilizer theorem and Cauchy's theorem. On eight sites take a
Sylow 2-subgroup of a point stabilizer and extend it to a Sylow
2-subgroup of the transitive group. Its orbit has size eight by the
index formula. By Sylow conjugacy in the symmetric group this action
can be relabeled inside the iterated pair-swap group of order 128.

[groups.py](groups.py) starts at the identity subgroup and adjoins a
representative from each remaining coset, stopping each path at
transitivity. Elements in one coset generate the same enlargement.
Every minimal transitive subgroup is reached because all its proper
subgroups are intransitive. There are 35 minimal groups, reduced to 11
representatives under conjugacy inside the group of order 128. This
reduction can retain equivalent descriptions under other permutations.

For each generator choose switches and an output sign. Switching the
site basis sets the input signs on a rooted spanning tree of generator
edges to zero. Pick one word for each group element and impose compatibility
of each generator times each word with the chosen product word. These
linear equations over two elements allow a uniform input flip and require
the same output sign. Elimination and normalization give two encodings on
seven sites and 788 on eight, with possible redundant encodings.
[switches.py](switches.py) checks the same sets by direct enumeration of
tree-normalized labels and propagation of actual masks.

### Exact real amplitudes

Propagate signs on unordered pairs. Conflicting signs within an orbit
force its amplitude to vanish. Each remaining edge orbit has one free
real parameter aᵢ and multiplicity mᵢ. The energy is ∑ mᵢ aᵢ². For each
input x, one linear form in these parameters and a free constant gives
the value of F. Global input reversal lets us fix the first sign.

[classify.py](classify.py) forms the cone of all parameters, constant
and radius with −R ≤ F(x) ≤ R. Its unit slice is bounded since every
coefficient is a signed average of F. The cone is full dimensional and
pointed. The code finds an independent row basis and starts with the
rays given by its inverse columns. It then adds the remaining halfspaces
one at a time. New rays come from intersections of a crossing two-face
with the cutting plane. The smallest face of two old rays is defined by
their common active rows. It is two-dimensional exactly when only those
two rays lie on it. At least dimension minus two shared rows are necessary.
All calculations use integer or rational arithmetic. Reversing row order
gives the identical primitive rays for every space.

A convex quadratic attains a maximum on a polytope at some vertex.
Across the enumerated spaces there are 56 and 19,964 vertex occurrences,
respectively, counting repetitions. [transitive.json](transitive.json)
records the full rational energy spectra and group summaries. The
witnesses above attain the bounds. For seven, the unshifted range is
[−21,15], so add 3 and divide by 18. For eight divide by 8.

### How asymmetric would a win have to be?

For any enumerated symmetry space, including relabelings and switchings,
orthogonally project the pair coefficients onto it. Averaging over the
finite signed action implements this projection. Apply the same output
sign to the constant term at each step to preserve the box. By the
Pythagorean identity, a win requires the discarded squared energy to exceed

* 9/14 − 49/108 = 143/756 on seven signs,
* 9/16 − 1/2 = 1/16 on eight signs.

These are absolute energies at unit radius. The test applies separately
to every such subspace, without assuming symmetry of the candidate.

## A neighborhood with no symmetry assumption

Let T = ((a+b)(c−d)+(c+d)(e−f)+(e+f)(a−b))/4 on any six core signs,
with arbitrary switches and overall sign. Then E T² = 3/4 and T takes
values 0, ±1. Put α = E[FT]/(3/4) and δ = 1−α. Since F is in the box,
δ ≥ 0. **If α ≥ 13/15 and there is positive crossing energy, then
ρ > 16/9.** The number of extra sites is arbitrary.

Fix the exterior signs y. Write the conditional function of the six signs as

    F(x,y) = U_y(x) + b(y)·x,

where U_y contains the core pairs and the constant q(y), including
exterior pairs. On the 48 contacts |T|=1, averaging x and −x gives

    |b(y)·x| ≤ 1 − T(x) U_y(x).

The right side has contact mean δ for every y. The contacts have zero
mean T and identity sign covariance, checked exactly by
[contacts.py](contacts.py). In particular the contact mean of U_y is
q(y), and |q(y)| ≤ δ follows by taking the mean of T times the right side.

Two finite inequalities suffice.

1. **Even part.** On the contacts, h = U_y − T satisfies T h ≤ 0.
   In the 16 coordinates of the core pair coefficients and constant,
   this is a pointed cone with 812 extreme rays. On each ray,
   ‖h‖² ≤ (27/4) δ², where the norm is the sum of squared coefficients
   and δ = −E[hT]/(3/4). All nonzero rays have positive δ. Slice at
   δ=1 and use convexity. Two cut orders agree, and evaluating the same
   inequality on all 323,112 box vertices from [PR #7](../recurrent-rings)
   gives a second route.
2. **Odd part.** For any vector b, ‖b‖² ≤ (9/4)(E_contact |b·x|)².
   The absolute-value average is linear on every sign chamber and
   positive away from zero. In dimension six an extreme ray annihilates
   at least five independent forms. Exact minors of all 42,504 choices
   of five out of 24 antipodal representatives give 1,574 distinct
   unoriented lines. Check each, then use convexity on the unit slice.

Let C, B, L denote squared coefficient energies on core, crossing and
exterior edges. By orthogonality, E_y ‖b(y)‖² = B and E_y q(y)² ≥ L.
Expanding the even bound and averaging gives

    C + L ≤ 3/4 − (3/2)δ + (27/4)δ²,
    B ≤ (9/4)δ²,      L ≤ δ²,      6D ≥ 2C+B.

Also S = C+B+L ≥ (3/4)(1−δ)² by projection. For δ ≤ 2/15 these imply
3/8 ≤ S ≤ 3/4 − (3/10)δ. Positive B implies δ > 0. On this interval
s(1−4s/3) is decreasing, so

    S(1−4S/3) ≥ (3/4−3δ/10)(2δ/5) > (17/8)δ² ≥ B/2+L.

Hence 3D ≥ S−B/2−L > 4S²/3. This proves strict loss in the entire
stated neighborhood. The overlap α is a projection coefficient, not
a Pearson correlation.

## Articulations and weak bridges

The [six-sign bound](../recurrent-rings) also excludes a strict win for
any graph made by attaching pieces of size at most six at single sites,
one piece at a time. Within a piece, reversing every sign preserves its
value. Thus its maximum or minimum can be attained with either value at
the attachment. The half-ranges add. Energies add because the pair
supports are disjoint and the global peak dominates every local load.
Sum 2Sᵢ ≤ 3Rᵢ√D. The result is strict if one piece has a strict inequality.
For seven or eight connected sites with such a decomposition some
nonconstant piece uses fewer than six sites, so strictness follows from
the six-sign equality classification.

Connectivity alone cannot give a uniform positive gap. Give each of
the 12 triangle edges magnitude m with its original sign, then attach
k = 1 or 2 new leaves of unit weight to the same core site.
The resulting support is connected for every m ≥ 1, and

    ρ = 4 (4m²+k) (4m+k)² / (12m²+k)² > 16/9.

As m grows, the score tends to 16/9. Any stronger lower bound with
a fixed gap needs an additional quantitative assumption.

## Asymmetric attacks and limitations

[search.py](search.py) runs 96 starts per size optimizing S/√D in the
unit box with SLSQP. Some starts perturb the triangle. Three settings
vary the minimum cut requirement. A second search with 160 starts per
size repeatedly maximizes a supporting linear functional of the sum
of the row norms over the whole box. Both paths can miss better points.
A nonzero peak coefficient is rescaled to magnitude 10,000 and all
coefficients are rounded before ranking. Every saved candidate is
rescored independently. Thresholds are inclusive with connectivity
required even at threshold zero.

| Search | Minimum cut | 7 signs | 8 signs |
| --- | ---: | ---: | ---: |
| Direct | 0 | 2.284222 | 2 |
| Direct | 1 | 2.340885 | 2 |
| Row support | 0 | 2.75 | 2 |
| Row support | 1 | 2.75 | 2 |

These are selected search outputs. The explicit weak-bridge family
does better at sufficiently small cuts. The seven-bit direct search
already beats the symmetry-restricted optimum, illustrating why
symmetry alone cannot settle the unrestricted question.

[replay.py](replay.py) uses the standard library to evaluate both
sharp witnesses, eight bridge controls and all 12 saved search slots
on every input. A candidate can win multiple slots. The verifier computes
variance from values, influence from bit flips, the optimal offset from
both endpoints, and participation from every cut. All scores are rational.

### What Lean verifies

[Collective.lean](../../math/OpenRecursionMath/Collective.lean) checks
the four compressed rational spectra by kernel reduction. It proves
convex extension and both score bounds from the checked spectra given
vertex coverage, the
projection separation test, the strict contact estimate from the scalar
energy inequalities, addition with a strict piece, and the bridge
inequality. Enumerating actions, vertices and rays, matching them to
the tables, reducing physical inputs to energies, and the asymptotic
limit remain outside Lean. The complete results combine mathematics,
exact computation and these conditional Lean theorems. The numerical
search plays no role in the bounds.

### Reproduction

Use the pinned Lean toolchain and run `bash scripts/check.sh math`
from the repository root. The Python scripts were tested with NumPy
2.3.5, SciPy 1.17.0 and SymPy 1.14.0. Keep assertions enabled. Run the
following from a clean checkout. The generators rewrite their local
outputs, so the example uses a temporary copy.

```sh
export OPENBLAS_NUM_THREADS=1
scratch=$(mktemp -d)
mkdir -p "$scratch/research" "$scratch/math/OpenRecursionMath"
cp -R research/{collective-order,recurrent-rings} "$scratch/research/"
cp math/OpenRecursionMath/Collective.lean "$scratch/math/OpenRecursionMath/"
base="$PWD/research/collective-order"
cd "$scratch/research/collective-order"
python3 switches.py
python3 replay.py > out.txt
diff -u replay.txt out.txt
python3 classify.py
python3 contacts.py
python3 tables.py
diff -u "$base/transitive.json" transitive.json
diff -u "$base/contact-ratios.json" contact-ratios.json
python3 search.py
python3 replay.py
```

The last two commands regenerate and check numerical candidates. Solver
outputs can vary across platforms. The earlier checks do not require the
search to be reproduced.

OpenAI Codex assisted with the mathematics, formalization, code and text.
