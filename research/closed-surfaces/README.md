# Frustration on closed triangulated surfaces

Can many signed face interactions lower the score below 16/9? In the
oriented model below, all real tetrahedral amplitudes obey this bound.
The equal-magnitude octahedron attains equality, but the winning polynomial
separates into two disjoint triangles. The 12-site meshes cannot beat 16/9
when every magnitude is at least 7/8 of the largest. The more strongly
distorted cases remain exploratory.

## Model and results

Each vertex i has two independent uniform signs xᵢ,yᵢ. Define
pᵢ = (xᵢ+yᵢ)/2 and mᵢ = (xᵢ−yᵢ)/2. Orient the surface consistently.
An oriented face (i,j,k) contributes

    wᵢⱼ pᵢ mⱼ + wⱼₖ pⱼ mₖ + wₖᵢ pₖ mᵢ.

Exactly one of pᵢ,mᵢ passes xᵢ. Thus at most one product on each face fires,
but different faces may interfere. Adjacent faces traverse their common
edge in opposite directions. Each directed edge appears exactly once.
All directed amplitudes may vary independently. The model omits pᵢpⱼ and
mᵢmⱼ terms. The proof does not cover arbitrary channel rotations or all
quadratics. This is a specific continuation of the earlier four-face example.

| Surface | Sites | Faces | All +1 | Best unit signs found | Best replay with all arcs live |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tetrahedron | 4 | 4 | 16/3 | 3 | 2.070979 |
| Octahedron | 6 | 8 | 64/9 | 16/9 | 16/9 |
| Icosahedron | 12 | 20 | 80/9 | 5 | 3.960392 |
| Periodic triangular torus | 12 | 24 | 32/3 | 128/27 | 4.366726 |
| Same torus after one edge flip | 12 | 24 | 112/9 | 2023/324 | 5.105376 |

Lower scores are better. Only the tetrahedron and octahedron sign scans
are exhaustive. The last column reports candidates, with all directed
weights nonzero. It makes no claim that the displayed values are optimal.
For instance, a tetrahedron can approach the triangle by shrinking nine
weights toward zero. The strict theorem gives no uniform gap without an
additional constraint.

## Normalization and two independent checks

For the unscaled sum F let R = max |F|, S = ∑ wᵢⱼ², Lᵢ = ∑ⱼ(wᵢⱼ²+wⱼᵢ²)
and D = max Lᵢ. We evaluate f = F/R and exclude R = 0. Then

    V = S/(4R²),     M = D/(8R²),     ρ = 4M/V² = 8DR²/S².

Indeed p and m are centered, uncorrelated and have second moment 1/2.
Distinct directed products are orthogonal, including opposite directions.
For either physical sign at site i the half-difference, up to the sign
itself, is (∑ⱼ wᵢⱼ mⱼ ± ∑ⱼ wⱼᵢ pⱼ)/2 before normalization. Orthogonality
gives the same influence on the two physical bits. In particular, the
score uses physical bit flips even when the search uses selectors.

1. [surfaces.py](surfaces.py) fixes the set A of plus sites. For fixed
   signs u on A, optimizing all remaining signs gives
   ∑ⱼ outside A |∑ᵢ in A uᵢ wᵢⱼ|. Scan the smaller side, transposing
   when needed. The sign of the first source can be fixed. In the integer
   replay all dot products are well within exact binary64 integer range.
2. [cube.cpp](cube.cpp) builds every value directly from physical signs,
   including all 16,777,216 vertices on each 12-site candidate. It checks
   the mean, radius, number of contacts, sum of squares and all bit flips.
   [replay.py](replay.py) compares these with the formulas by exact rational
   arithmetic. See [replay.txt](replay.txt). The two implementations share
   the listed directed edges and coefficients.

## Why the tetrahedron cannot escape

[SurfaceMatching.lean](../../math/OpenRecursionMath/SurfaceMatching.lean)
proves the coefficient inequality and its equality obstruction from the
signed cut box. The preceding reduction of the Boolean moments to S and D
is a written derivation, independently tested by the cube replay.

Normalize R to 1. Let W be the entrywise absolute values. A singleton cut
and its complement give row and column sums at most one. Two disjoint
arcs have combined weight at most one. Select their tails, align both
products, then reverse both signs of one arc. Averaging cancels the cross
terms. These arguments are formalized in `budgets` and `two_arcs`.

* If S ≤ 2, summing the loads gives 2S ≤ 4D and ρ ≥ 2.
* Otherwise a permutation selects weight at least S. To see this, complete
  W to a doubly stochastic matrix by adding the outer product of its row
  and column deficits divided by their common total, doing nothing when
  that total is zero. Peel a supported perfect matching using finite Hall
  and recurse on the number of positive entries. Since W is nonnegative,
  the maximum permutation weight dominates its self-inner-product S.
  This argument is the general lemma `fractional`.
* A fixed-point-free permutation on four sites splits into two disjoint
  arc pairs, giving at most 2. Thus some site k is fixed. Its diagonal
  coefficient is zero. Cauchy on the other three terms, and their incident
  loads, give **2S² + 3Lₖ ≤ 9D**. In the three remaining loads the selected
  squares occur twice and all edges touching k are additional contributions.
* Therefore ρ ≥ 16/9. Equality requires Lₖ = 0. With every site active,
  the inequality is strict. See `tetra_cut` and the [Lean example](../../math/Examples.lean).

The free optimizer found 16/9 using only three directed arcs. The run
with a lower magnitude constraint on every coordinate retained all twelve.
This distinction prevents a degenerate triangle from being counted as a
fully interacting tetrahedron.

## Why the octahedron ties

For unit signs one can switch a row or column sign independently by a
signed permutation of the two physical bits at one site. Fix a spanning
forest in the bipartite graph of rows and columns. Exhausting its remaining
signs gives 32 tetrahedral and 8,192 octahedral classes. In each scan exactly
one class minimizes R. These are sign-switching classes, before vertex
permutations. [search.txt](search.txt) shows the radius histograms.

The chosen octahedral representative is symmetric. In general,
`symmetric_split` proves F = (xᵀWx − yᵀWy)/4 for a signed symmetric
matrix W. For the minimizing representative, define

    T(a,b,c,d,e,f) = ((a+b)(c+d) + (c−d)(e−f) + (e+f)(a−b))/4.

This is the old triangle with d reversed. The normalized function is
(T(x) − T(y))/2. [controls.py](controls.py) verifies the identity on all
4,096 inputs. A connected mesh can therefore hide two disjoint functions.

## A sign-independent obstruction on larger surfaces

For a fixed cut choose independent uniform signs on the sources and
maximize the sink signs. At a sink with k incoming cut edges of magnitude
one, the expected contribution equals the mean absolute sum of k independent
signs. This holds regardless of the fixed edge signs. The sinks may be
correlated. Linearity of expectation suffices. The maximum is at least the
mean, and every attainable sum has the parity of the cut size.

| Surface | Source indices | Sink degrees | Mean | R at least | ρ at least |
| --- | --- | --- | ---: | ---: | ---: |
| Tetrahedron | 3 | 1,1,1 | 3 | 3 | 3 |
| Octahedron | 3,4,5 | 3,3,2 | 4 | 4 | 16/9 |
| Icosahedron | 0,3,6,10,11 | five 3s and two 2s | 19/2 | 11 | 121/45 |
| Torus | 0,3,6,9 | six 3s and two 2s | 11 | 12 | 8/3 |
| Flipped torus | 0,1,7,10 | six 3s and two 2s | 11 | 12 | 28/9 |

This proof uses equal magnitudes. The integer parity step generally
disappears for unequal amplitudes. The cuts and expectations are replayed
in [controls.txt](controls.txt). This argument is separate from Lean.

## Stability under unequal amplitudes

On the icosahedron and either torus mesh, **a strict improvement requires
some magnitude below 7/8 of the maximum**. This includes arbitrary signs.
Normalize the largest magnitude to one. Find the unit-sign witness above
on the same support with the same signs, and keep that physical input.
Write C for its number of active arcs and h for their signed sum. Of the
C terms, (C+h)/2 are positive. Each positive term can lose at most 1/8.
A negative term can only become less negative. Therefore

    R ≥ h − (C+h)/16 = (15h−C)/16.

The icosahedron has C = 19, h ≥ 11, so R ≥ 73/8. Both torus cuts have
C = 22, h ≥ 12, so R ≥ 79/8. Each squared weight contributes to two
loads. Averaging over twelve sites gives D ≥ S/6. Using S ≤ 60 or S ≤ 72
in ρ ≥ 4R²/(3S) yields the following strict gaps.

| Mesh | Guaranteed score in the band |
| --- | ---: |
| Icosahedron | 5329/2880 ≈ 1.85035 |
| Torus, with or without the diagonal flip | 6241/3456 ≈ 1.80584 |

Lean proves the perturbation inequality in `robust_cut` and the strict
scalar comparison in `twelve_site_gap`. The cut counts, the existence of
the unit-sign witness by averaging and parity, and the reduction to
the scalar hypotheses are the written parts of this argument. The
7/8 condition is sufficient and has not been optimized.

## Topology and defects

The mesh checks require a connected face dual, one traversal per directed
edge, one link cycle at every vertex and consistent orientation. The three
spherical surfaces have Euler characteristic 2. The periodic 4×3 triangular
mesh and its flipped version have characteristic 0, hence genus one.

Hold the unweighted torus fixed. The all-positive score is 32/3.
Reversing both directions on bond 0–1 changes the two adjacent face
products and reduces the contact count from 272 to 120. The radius stays
24. Instead reversing every bond across the periodic x seam leaves each
face product positive but gives negative product along the noncontractible
cycle 0–1–2–3–0. The radius falls to 18 and the score to 6. These products
use the symmetric bond signs of the controls. They diagnose a twist under
ordinary vertex sign changes. No invariance under arbitrary independent
row and column switches is assumed.

The geometric defect replaces diagonal 0–5 by 1–4. Two sites lose one
neighbor and two gain one. Genus and face count stay fixed. The two joint
searches happened to return the same integer radius 3106. The flipped
candidate has higher peak load, 614,887 versus 515,360, for a relatively
small energy gain. Comparisons between optimized candidates are descriptive.
They do not isolate a universal causal effect of genus.

## Corner-sharing displacement control

As a separate test inspired by distorted coordination cages, take two
single-sign octahedra joined at one corner, for 11 physical bits. In each
cell use the expanded triangle with its channel orientations
chosen to give (a+b)(c−d)+(c+d)(e−f)+(e+f)(a−b). Equivalently reverse
d in T. Divide each input by its squared distance to a displaced center.
For offset t the squared distances are (1+t)² at the shared corner,
(1−t)² opposite and 1+t² at the other four sites. Add the cell outputs
and normalize once by their joint radius.

| Offset | Variance | Peak influence | Score |
| ---: | ---: | ---: | ---: |
| −0.08, toward shared vertex | 0.279235 | 0.125000 | 6.412540 |
| 0 | 0.375000 | 0.125000 | 3.555556 |
| +0.08, away | 0.279235 | 0.065821 | 3.376652 |
| +0.10, away | 0.261412 | 0.062500 | 3.658377 |

The equal and opposite offsets preserve variance while changing peak
influence. The shared load equals the opposite load when
2((1−t)/(1+t))⁴ = 1, at t ≈ 0.08643. These are illustrative static
couplings. The calculation makes no prediction of conductivity,
viscosity, ion dynamics or dissipation.

## Search limits and reproduction

* [surfaces.py](surfaces.py) gives [witnesses.json](witnesses.json).
  For 12 sites the sign search takes four seeded walks of 80 proposals.
  A coordinate pass then varies integer magnitudes while retaining support.
* [amplitudes.py](amplitudes.py) releases all 12 or 24 amplitudes in SLSQP
  with the complete cut constraints. The free run permits zeros. The live
  run fixes the initial signs with magnitude at least 0.025 during solving.
  All 128 tetrahedral runs and 26 of 32 octahedral runs reported success.
  Both the starts and returned vectors, including unsuccessful exits, are
  rounded and normalized by their exact radii. The live replay requires
  nonzero rounded entries. The chosen weights are in [continuous.json](continuous.json).
* [joint.py](joint.py) holds the 12-site sign patterns fixed. It proposes
  simultaneous changes in the magnitudes by a linear program with cut
  separation, fixed total magnitude and a cap on linear incident sums.
  These sums are a proxy for the quadratic loads. The actual score decides
  acceptance after rounding and trying three step lengths. The LP provides
  search directions only. See [joint.json](joint.json).
* Every vector uses lexicographic directed edge order. Exact replay does
  not require SciPy or a repeat of floating-point optimization. Leave
  assertions enabled. Candidate generation used NumPy 2.3.5 and SciPy
  1.17.0. Numerical trajectories can differ across environments.

From the repository root, verify Lean and the committed candidates first.

```sh
bash scripts/check.sh math
cd research/closed-surfaces
export OPENBLAS_NUM_THREADS=1
g++ -std=c++17 -O3 -Wall -Wextra cube.cpp -o /tmp/or-cube
python3 replay.py /tmp/or-cube > /tmp/or-replay
diff -u replay.txt /tmp/or-replay
python3 controls.py > /tmp/or-controls
diff -u controls.txt /tmp/or-controls
```

To regenerate the searches separately from the same directory, run

```sh
scratch=$(mktemp -d)
cp *.py "$scratch/"
(cd "$scratch" && python3 surfaces.py && python3 amplitudes.py && python3 joint.py) > "$scratch/search.txt"
diff -u search.txt "$scratch/search.txt"
(cd "$scratch" && python3 replay.py /tmp/or-cube)
```

OpenAI Codex assisted with the proofs, code, experiments and exposition.
