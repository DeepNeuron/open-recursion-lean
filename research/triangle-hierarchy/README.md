# Can mutually exclusive triangles beat 16/9 at depth?

For uniform independent signs, write V for variance, Iᵢ for the expected
squared half-difference at coordinate i, and M for the largest Iᵢ. At
degree cap d the score is ρ = d²M/V². Lower is better. We require V > 0.

**Result.** Multiplying triangle layers worsens the score strictly.
More generally, exclusive routes of width at most d, using each pair at
most once along a route, satisfy ρ ≥ d²/(d+1) for d ≥ 3. A finite search
that permits repeated pairs reaches 16/9 again after degree collapse.
These statements leave general quadratics, other forms of overlap and the
Song–Yue conjecture open.

## 1. Construction and exact score

For each pair of signs define pᵢ = (aᵢ + bᵢ)/2 and mᵢ = (aᵢ − bᵢ)/2.
Exactly one channel passes the first sign. In

    T = p₁m₂ + p₂m₃ + p₃m₁

each pair of terms needs opposite channels at a common site. Thus at
most one fires. Twelve quadratic Walsh coefficients have magnitude 1/4,
with four touching each bit. Consequently V = 3/4, M = 1/4. Averaging
k copies on fresh bits gives V = 3/(4k) and M = 1/(4k²), preserving 16/9.

Now give each firing edge the same continuation on fresh sites. With
H₀ = 1, the recursive step is Hₕ₊₁ = Σᵢ pᵢ mᵢ₊₁ Hₕ (indices cyclic).
So Hₕ is the product of h independent triangle layers. It has 3ʰ
candidate routes. At most one fires. Every term chooses one edge per
layer, with the three edges sharing the layer's sites.

| Depth h | Bits | Degree | V | M | ρ |
|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 2 | 3/4 | 1/4 | 16/9 |
| 2 | 12 | 4 | 9/16 | 3/16 | 256/27 |
| 3 | 18 | 6 | 27/64 | 9/64 | 256/9 |

For every h ≥ 1 the expansion has distinct masks, each of size 2h, with
squared coefficient 16⁻ʰ. There are 12ʰ masks. Each bit sees a third of
the energy. Hence V = (3/4)ʰ, M = V/3 and ρ = (4h²/3)(4/3)ʰ. M goes
down, but the degree penalty grows and the denominator loses variance
twice. The Lean proof factors the sums over masks without expanding a
cube or listing the 12ʰ masks.

## 2. Can changing the routes or weights rescue it?

Let each route k request one channel at each site in a nonempty set Sₖ
of size at most d. Sites are sign pairs. Every two different routes must
request opposite channels somewhere they overlap. The output is zero
when idle. Otherwise it is the active route's weight (absolute value at
most one) times the product of the first signs at its sites. This is the
sum of the weighted channel products. Sites may be shared across routes.
The width cap is a valid polynomial degree cap since each channel is
linear. In the formal theorem d is the supplied width cap. Do not
substitute a smaller degree unless the width hypothesis still holds.

### Counting conflicts

Let eₖ be the expected squared output on route k, including its activation
probability. Let E = Σₖ eₖ. Zero-output inputs can be assigned an arbitrary
route at zero cost. Let Lᵢ = Σ_{k visiting i} eₖ.

Flipping both bits of a visited site preserves its parity and negates
the output. A simultaneous flip has expected squared half-difference at
most the sum of the two individual influences. Indeed, on a square the
sum of the four squared edge differences minus the sum of the squared
diagonal differences equals the squared alternating sum of its values.
Averaging gives Lᵢ ≤ 2M. This step allows arbitrary correlations between
the branches.

Write Cₖ for the sum over Sₖ of the mass requesting the opposing channel.
Every other route is counted at least once, so E − eₖ ≤ Cₖ. Its own mass
excludes eₖ at each site, hence Cₖ ≤ d(2M − eₖ). Combining gives

    d E ≤ 2d M + (d−1) Cₖ.

At a site with opposing masses a,b the weighted conflict sum counts 2ab.
This is at most (a+b)²/2 ≤ M(a+b). Summing yields

    Σₖ eₖ Cₖ ≤ M Σᵢ Lᵢ ≤ M d E.

Multiply the previous pointwise inequality by eₖ and sum. Cancel dE to
obtain E ≤ (d+1)M. Since 0 < V ≤ E ≤ 1, this implies

    ρ ≥ d²/(d+1) ≥ 9/4 > 16/9    for d ≥ 3.

The theorem applies also to unbalanced trees with different continuation
functions if they satisfy these conditions. A repeated pair within one
path can turn a channel into its square, losing the sign reversal. Such
a path needs a new argument.

### What happens at width two? (paper argument)

If all routes share a site, its load is E, giving ρ ≥ 2 at cap two.
Otherwise the nonempty pairwise-intersecting supports, each of size at
most two, must be the edges of a triangle. Indeed, take two distinct
edges ab and ac. Some route misses a, so it must use bc. No further
support shape meets all three. At each site the two incident edge types
must request opposite channels, fixing both requests for every edge.
Two copies of a single edge would then fail to conflict. There are
exactly three routes. Each fires with probability 1/4, so E ≤ 3/4.
Some site carries at least 2E/3 and M ≥ E/3. Thus ρ ≥ 4/(3E) ≥ 16/9.
This classification is separate from the Lean bound for d ≥ 3.

## 3. Independent finite attack

The Python audit builds truth tables directly. It recomputes V and M
from vertex and edge differences at depths 1–3 and measures the exact
degree by an integer Walsh transform. A deliberately reversed channel
violates the box bound and serves as a negative control.

For the second attack keep the root triangle on sites 0,1,2. Each edge
gets its own child on three sites chosen from 0,1,2,3, forcing reuse of
at least one ancestor site along that branch. For each child choose one
of four triples (sorted cyclic order), independently swap the two channels
at any of its three sites, and independently sign each of its three
terms. This gives 256 choices per child and 256³ = 16,777,216 raw
assignments. The root masks the child outputs into disjoint domains.
Deduplicating each masked child leaves 98 functions per branch, hence
98³ = 941,192 distinct outputs. All are bounded by construction.

The audit sums their unnormalized integer Walsh transforms, discards the
constant coefficient for variance, and measures degree on the actual
nonzero spectrum. With 256 inputs the sum of squared transform entries
is at most 256². All array operations here fit signed 64-bit integers.
Ratios are ranked by exact Python integer cross-products and each winner
is rechecked directly against all inputs and all coordinate flips.

| Actual degree | Distinct functions | Best V | Best M | Minimum ρ |
|---:|---:|---:|---:|---:|
| 2 | 20 | 3/4 | 1/4 | 16/9 |
| 4 | 941,172 | 11/16 | 1/4 | 1024/121 |

Some apparent depth disappears by cancellation. No function in this
finite panel beats the starting score. This search does not cover
arbitrary real child weights, extra sites, or all deeper reuse patterns.

## Verification map

- [Triangle](../../math/OpenRecursionMath/Triangle.lean) checks the base gate, disjoint averages, and the endpoint ratio.
- [TriangleHierarchy](../../math/OpenRecursionMath/TriangleHierarchy.lean) proves boundedness, expansion, distinctness, mask size, exact moments, maximum and strict growth for the shared continuation.
- [Exclusive](../../math/OpenRecursionMath/Exclusive.lean) proves the weighted packing argument, simultaneous-flip inequality, and obstruction on the actual Boolean cube. The specialization `weighted` proves boundedness and reversal for the channel rule internally. The assumptions include positive variance, nonempty sites per route, and an upper bound M on every bit's influence.
- [Examples](../../math/Examples.lean) checks the three numerical scores, a sample plan and axiom reports. The finite reuse search is independent of the Lean proofs. No search output is imported into Lean.

Run these commands from the repository root.

```sh
bash scripts/check.sh math
python3 research/triangle-hierarchy/audit.py
```

The Python check needs Python 3.10+ and NumPy. Compare with [replay.txt](replay.txt).
OpenAI Codex assisted with the proofs, audit and exposition.
