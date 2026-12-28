# Recurrent twisted rings

Two signed three-cycles can reach 16/9 exactly at the second tick. For
six independent signs the floor survives **every** choice of pair
coefficients and constant offset. This includes the complete graph,
where each of the 15 edges has its own amplitude. We obtain this
computer-assisted result by exact vertex enumeration and a conditional
Lean proof. Larger rings remain open in this analysis.

## What can feed back without raising degree?

Let X = diag(x) for a fixed sign input x. Use a matrix of channel states
with a start and end site. The physical recurrence starts at zero and uses

    Q(t+1,x) = X B(t) X + (X A(t) X + g(t) Q(t,x)) Q(t,x).

A is the transport matrix and B injects a signal. The state itself modifies
the transport through the quadratic term g Q². This is an idealized
autocatalytic feedback law. We make no claim about the dynamics of any
specific crystal. All parameters are independent of x. The input stays
fixed through a run.

For a single ring with predecessor map σ, Bᵢⱼ = 1[j=σ(i)] and
Aᵢⱼ = λ sᵢ 1[j=σ(i)], setting g = 0 and taking row sums recovers
qᵢ(t+1) = xᵢ x_{σ(i)} (1 + λ sᵢ q_{σ(i)}(t)). For interacting rings
we keep the endpoints as memory instead of immediately summing them.

The key cancellation is (xᵢxₖ)(xₖxⱼ) = xᵢxⱼ. Since X² = I, induction gives

    Q(t,x) = X K(t) X,     K(t+1) = B(t) + (A(t) + g(t) K(t)) K(t).

Thus any fixed linear readout has degree at most two, at **every finite
time**, even when the state grows. The result needs no stability assumption.
The dynamics of K can be nonlinear but are input-independent. No such
conclusion follows for disjoint-endpoint products, changing input streams
or a stopping rule selected from the observed state.

### Unrestricted transport is universal for this observable class

Take B = P, a signed permutation with any cycle structure. The product of
signs on a cycle is its twist. Since P⁻¹ = Pᵀ, any target W is realized by

    A = (W − P) Pᵀ − g P,       K(2) = P + (A + g P) P = W.

Consequently unrestricted transport with a sum readout is exactly as
expressive as pair quadratics plus a constant. Use one triangular half of W
for arbitrary pair coefficients and its trace for the offset. This includes
nonlocal programs. Locality restrictions on A can shrink the class.
The two-tick identity also means that finding a strict improvement in the
unrestricted model is equivalent to finding one directly in coefficient
space at that size.

## A planted equality test

On inputs (a,b,c,d,e,f), let W be symmetric, with zero diagonal and upper
triangle given by the coefficients of

    (a+b)(c−d) + (c+d)(e−f) + (e+f)(a−b).

P sends each index i to i+2 modulo six with sign (−1)ⁱ. Its cycles
(0,2,4) and (1,3,5) have opposite twists. Use the program above with g=1.
The physical readout sums all entries of Q. At tick two, division by 8
recovers the [triangle](../../math/OpenRecursionMath/Triangle.lean) exactly.
This example was designed from the known extremizer. For the control,
keep P and A fixed and switch off g.

| Tick | Gain | Output range | Raw score | Best constant shift |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | [−4, 4] | 3.555556 | 3.555556 |
| 2 | 1 | [−8, 8] | 16/9 | 16/9 |
| 2 | 0 | [−10, 10] | 3.566529 | 3.566529 |
| 3 | 1 | [12, 28] | 48.782222 | 3.982222 |
| 4 | 1 | [−36, 72] | 8.928544 | 5.022306 |

The gain improves the second tick in this program. It does not make
further iterations progressively better.

## Six-sign bound, including the constant term

Write F(x) = c + ∑_{i<j} wᵢⱼ xᵢxⱼ. Let R = max |F|, S = ∑ wᵢⱼ² > 0,
Dᵢ = ∑_{j≠i} wᵢⱼ² and D = max Dᵢ. The unordered coefficient is the sum
of both directed contributions. Distinct sign pairs are orthogonal on
the uniform cube. The variance and maximum half-difference influence
of F/R are S/R² and D/R². We minimize ρ = 4 D R² / S². Allowing the best
constant shift replaces R by (max F − min F)/2. The raw score keeps c.

For six signs we certify the stronger inequality

    ∑ᵢ √Dᵢ ≤ 3 R.                                               (1)

By summing the loads, 2 S = ∑ Dᵢ ≤ √D ∑ √Dᵢ ≤ 3 R √D.
Squaring proves the floor. Here is how to check (1).

### Coverage by exact enumeration

Normalize R to one. Simultaneous reversal lets us fix x₀ = 1. The 32
remaining assignments and both output senses give 64 inequalities Gv ≤ 1
for v = (w,c). Their intersection is a full-dimensional bounded polytope.
Zero is interior and each coefficient is a uniform signed average of F.
The left side of (1) is convex, so it suffices to check all vertices.

[six.py](six.py) walks the vertex graph modulo site permutations, input
sign flips and overall output negation. Each symmetry preserves both
feasibility and the sum of row norms. A stored point (w,c,r) is a primitive
integer vector with positive denominator r. Each orbit is expanded in
full for exact membership tests. At every representative the code does
the following.

1. Form the inward tangent cone from the negatives of the active rows.
   Verify rank 16 and invert an independent basis over the rationals.
   Positive integer multiples of the inverse columns generate the
   initial simplicial cone.
2. Add the remaining active halfspaces by double description. Keep rays
   on the nonnegative side. Each new ray comes from a two-face crossing
   the cutting plane, since a nontrivial cut through a relative interior
   lowers the face dimension by one. The smallest face containing two
   old rays is cut out by their common active rows. It is two-dimensional
   exactly when it contains just those two rays. At least 14 shared rows
   are necessary. The code uses incidence bitsets and integer intersections.
3. Follow each extreme direction to the first blocking constraint using
   rational comparisons by cross multiplication. Verify feasibility,
   reduce by the gcd and queue any previously unseen orbit.

Closure under neighbors covers the entire polytope. To see connectivity,
choose a linear functional uniquely maximized at any desired vertex.
At every other vertex there is an improving feasible direction toward
that target, hence an improving extreme ray of the tangent cone.
Following improving edges terminates at the target.

The two traversals start at the constant function and a triangle,
respectively. They reverse the basis row order and cut tie order and
produce identical sets of **323,112 vertices in 26 orbits**. They share
the same algorithm. Bounds asserted before multiplications keep every
integer intermediate below the signed 64-bit limit. The orbit encoding
checks the signed 16-bit range before packing.

### Checking loads and equality

For each primitive representative, bound each row norm from above in
thousandths using an integer square root. The six charges sum to at
most 3000 r. [audit.py](audit.py) uses only the Python standard library.
It reconstructs the active rows on all 64 inputs, checks full rank with
rational elimination, computes loads by flipping physical bits and
checks the Lean table byte for byte. This independently checks each
listed representative. Coverage relies on the traversal.

Exactly 960 normalized vertices have tight budgets. The code verifies
that this set is precisely the orbit of W above, with zero offset and all
six row norms equal to 1/2. Every other vertex is strictly below (1).
For equality a convex decomposition can use only those tight vertices.
Mixing two different ones strictly decreases the norm of at least one
row, since the row vectors there are different with equal positive norm.
Thus the only normalized equality cases are the 960 points of that orbit.

### Lean boundary

[Recurrent.lean](../../math/OpenRecursionMath/Recurrent.lean) proves the
transport identity, induction, readout expansion and arbitrary target
construction. The planted example is proved pointwise equal to the
existing triangle and its box and per-bit score follow in Lean.
The kernel checks all 26 numerical load and charge records by ordinary
`decide`. The `vertex` and `score` theorems use the dual allocation and
conic combination lemmas from [PR #6](../../math/OpenRecursionMath/LatticeBound.lean).
For each generator, put one copy of each edge weight at each endpoint.
Cauchy bounds the doubled pairing with any vector of peak row norm t
by 3 r t. Add these bounds with nonnegative weights and test against w
itself. Lean requires the generator decomposition, allocation and
matching to the table as explicit hypotheses. The traversal, the
physical identification of its rows and the equality classification
remain outside Lean. No search output is imported as an axiom.

## Attacking larger rings

[search.py](search.py) uses two rings of equal length with all four twist
choices. A row of A can couple to itself, the forward and backward sites,
the opposite ring at its site and the next site of the opposite ring.
For each size and twist we run 12 local searches of 81 evaluations each
with integer weights in [−2,2], gain ±1 and horizons 2, 3 and 4.
We select by the exact score with the best constant shift, then run the
same winner again with g=0. The comparison favors the selected gain.
The off controls are not reoptimized.

[free.py](free.py) attacks the problem in a different way. It varies
all pair coefficients directly using the two-tick identity. Under
|F| ≤ 1 it maximizes S/√D with SLSQP, a free constant and an auxiliary
upper bound for D. At each size six starts are random, six are near
the embedded triangle and six include a lower bound on every load.
The last group starts from random unit signs and requires Dᵢ ≥ 1.01 S/n
during optimization. We require Dᵢ ≥ S/n after rounding, half the average
load. The nonzero coefficient of largest absolute value is scaled to
magnitude 1000 and the rest rounded to integers. We score the resulting
integer program from scratch. This is a nonconvex search.

| Inputs | Best sparse | Dense random | Near triangle | Dense with load floor |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 3.375000 | 16/9 | 16/9 | 2.852919 |
| 8 | 4.213921 | 16/9 | 16/9 | 2 |
| 10 | 5.212178 | 1.865443 | 16/9 | 2 |
| 12 | 5.719103 | 2 | 16/9 | 2 |

All entries here use the best constant shift. Only the six-bit lower
bound is proved. Each saved larger example at 16/9 has precisely six
active inputs after rounding. The random ten-bit output uses every bit
but splits into a six-bit triangle and a disjoint four-cycle with edge
magnitudes 707 and 1000 respectively. The saved load-constrained examples
on 8, 10 and 12 bits have connected output graphs and attain 2. None of
these observations implies a uniform gap for larger connected graphs.
A tiny connecting edge can change connectivity with little effect on ρ.

[replay.py](replay.py) evolves the physical state separately at **every**
input for each of 49 programs. It computes the full Walsh transform,
rejects all degrees other than zero and two, recomputes the variance and
every physical flip load, and compares the radius endpoints and both
exact scores to the coefficient calculation. The last column in
[replay.txt](replay.txt) lists sizes of nontrivial components of the
output pair graph. As a negative control, multiplying the two disjoint
first-tick channels 0→2 and 1→3 gives a detected degree-four term.
For the selected integer ranges, each state row has absolute sum at most
72,876. Even 4096 squared outputs of size 12 × 72,876 fit in int64.
The quotients use arbitrary-precision integers.

## Reproduction

From the repository root with the pinned Lean toolchain run
`bash scripts/check.sh math`. For the scripts use Python with NumPy 2.3.5,
SciPy 1.17.0 and SymPy 1.14.0. Leave assertions enabled.

```sh
cd research/recurrent-rings
export OPENBLAS_NUM_THREADS=1
scratch=$(mktemp -d)
python3 audit.py
python3 replay.py > "$scratch/replay.txt"
diff -u replay.txt "$scratch/replay.txt"
cp *.py "$scratch/"
(cd "$scratch" && python3 six.py)
diff -u vertices.jsonl "$scratch/vertices.jsonl"
(cd "$scratch" && python3 search.py && python3 free.py && python3 replay.py)
```

The last command regenerates the numerical search. Floating-point
optimization can vary across platforms. Replaying the committed witnesses
and traversing the six-sign polytope use no floating-point optimization.

OpenAI Codex assisted with the mathematics, formalization, software and writing.
