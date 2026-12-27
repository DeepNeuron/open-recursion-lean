# Disorder, broken symmetry and frustrated bonds

For a real pair interaction on **at most nine signs**, a score below
16/9 requires **more than twelve effective edges**. This counts how widely
the squared couplings are spread. Signs, zeros and a constant offset are
free. All seven or eight sites being active makes the exclusion strict.
No symmetry or assumption about how the sites are embedded is needed.

A large ratio between two bond strengths alone says little. Adding one
tiny bond can make that ratio arbitrarily large. We use the inverse
participation ratio K of the squared couplings. Aperiodicity is explored
separately through finite windows of an aperiodic word. These results
leave general asymmetric interactions open.

## Normalization and main result

For independent uniform signs let g = ∑_{i<j} wᵢⱼ xᵢxⱼ, S = ∑ wᵢⱼ² > 0,
Dᵢ = ∑ⱼ wᵢⱼ², D = max Dᵢ and R = (max g − min g)/2. The best additive
constant centers this interval. The score to minimize is ρ = 4DR²/S².
See the [earlier connected-order analysis](../collective-order).

Divide all weights by √S for the proof. In these units S = 1, write
dᵢ for Dᵢ, u = max dᵢ, p = ∑ dᵢ², r = R², and let W be the symmetric
zero-diagonal matrix of the normalized bonds. All edge sums include
**every** unordered pair, including zeros. Put

- ℓ = ∑ wᵢⱼ⁴ = 1/K, so K equals the edge count for equal nonzero magnitudes.
- hᵢⱼ = (W²)ᵢⱼ, H = ∑ hᵢⱼ² and T = ∑ wᵢⱼ hᵢⱼ, with i < j in all three sums.

Then ρ = 4ur. On any number of sites the following tests are sufficient
to exclude a strict win.

1. u ≥ 10/27 gives a strict loss.
2. 4u(3 − 3p + 4ℓ + 2H) ≥ 16/9 suffices by the moment test below.
3. If u ≥ 2/9, the simpler condition ℓ + H/2 ≥ 1/12 suffices. In particular
   K ≤ 12 works. For n ≤ 9 the load condition follows from ∑ dᵢ = 2.

Hence a strict win on 7–9 sites needs K > 12, small enough two-step
energy H, and u < 10/27. Destructive interference can reduce H when
two paths between the same ends have opposite signs. Even perfect
cancellation leaves the ℓ term. The squared coefficient of variation of
the squared weights on all m = n(n−1)/2 pairs is m/K − 1. The K test
therefore covers CV² ≥ 3/4, 4/3 and 2 for n = 7, 8 and 9 respectively.

## Derivation and Lean boundary

[Disorder.lean](../../math/OpenRecursionMath/Disorder.lean) proves the
inequalities from explicit moment, row and normalization hypotheses.
The mapping from an arbitrary graph to those hypotheses is given here.
It is external to Lean. [replay.py](replay.py) independently checks the
identities on the retained integer examples.

### Why signed four-cycles cannot erase everything

Uniform sign averaging keeps exactly the products with all vertex
multiplicities even. Thus E g² = 1. A triangle has six orderings and
appears three times in T, giving E g³ = 2T. For the fourth moment,
four equal edges or two repeated pairs contribute 3 − 2ℓ. Four distinct
edges must form a four-cycle. Write C for the sum of signed products
over unoriented simple four-cycles counted once. Then

    E g⁴ = 3 − 2ℓ + 24C.
    tr W⁴ = p + 2H = 2p − 2ℓ + 8C.
    E g⁴ = 3 − 3p + 4ℓ + 6H.

For the trace, the two possible backtracks contribute p each. Walks
repeating one edge are double-counted by 2ℓ. Each simple cycle has four
starts and two directions.

Let |g+c| ≤ √r. Test the squared box against g². By Cauchy, T² ≤ H.
Lean's `moment` proves

    r ≥ E g⁴ + 4cT + c² ≥ E g⁴ − 4T² ≥ 3 − 3p + 4ℓ + 2H.

This step allows skewness and optimizes away the free offset.

### Why one overloaded site cannot help

At a maximum-load site i, split (g+c)/√r = b + xᵢa where a is the linear
row ∑ⱼ wᵢⱼ xⱼ/√r and b contains the remaining terms. Both ignore xᵢ.
The two possible signs give |a|+|b| ≤ 1. Let V = 1/r and z² = uV with
z ≥ 0. Then 0 < V ≤ 1 by averaging the squared box, E a² = z² and
E b² = (1−u+c²)/r ≥ V−z². By the linear expansion, a is odd under
simultaneous reversal and the sum of its half-difference influences
equals E a².

The absolute response |a| is even. In its Walsh expansion there is
no singleton term, so twice its variance is at most its total influence.
Taking absolute values cannot increase any half-difference magnitude.
Hence (E |a|)² ≥ z²/2 and E |a| ≥ 12z/17. The lemmas `expand`,
`even_gap`, `absolute_row` and `row_bound` prove this argument and

    V ≤ E(1−|a|)² + z² ≤ 1 − 24z/17 + 2z².

A score ≤ 16/9 would force V ≥ 3z/2 and thus z ≥ 3u/2. If u ≥ 10/27
then 5/9 ≤ z ≤ 2/3. On this interval the convex quadratic
1 − (24/17 + 3/2)z + 2z² is strictly negative at both endpoints and
therefore throughout, contradicting the row bound. This is `peak`.

### Closing the interval

Under ℓ+H/2 ≥ 1/12 the moment bound gives r ≥ 10/3 − 3p.
For 2/9 ≤ u ≤ 1/3, p ≤ 2u, so

    ur − 4/9 ≥ 6(u−2/9)(1/3−u) ≥ 0.

Equality requires every positive load to equal u and u to be an endpoint.
That forces either nine or six active sites. For 1/3 < u ≤ 10/27 use
p ≤ 5u² + (2−5u)². To see this, put t = 2−5u. If at most five loads
exceed t, sum d² ≤ td + u(u−t)·1[d>t]. Otherwise sum
d² ≤ (u+t)d − ut·1[d>t] with at least six subtractions. Both give the
same upper bound. Consequently

    ur − 4/9 ≥ (u−1/3)(−90u² + 30u + 4/3) > 0.

The concave bracket is positive at both endpoints. See `envelope`,
`concentration` and the combined theorem `obstruction`.

The six-site triangle in the replay attains equality with K = 12 and
H = 0. For K ≤ 12 one can also exclude an all-active nine-site tie
outside Lean. Equality would force H = 0 and W² = (2/9)I. A real
symmetric matrix with those eigenvalues in absolute value and zero
trace must have even dimension.

## Exact sign attack

Use the Fibonacci substitution 0 → 01, 1 → 0 starting at 0. Take
successive gaps 1 + bit starting at zero-based position 3, giving
positions 0, 1, 3, 4, 6, 7, 8, 10. Truncate for seven sites. At distance
d use magnitude floor(10000/(d+s)²). Each site has a distinct sorted
absolute row, ruling out every nonidentity permutation even with vertex
sign switches. This is a finite symmetry test. The experiment makes
no claim about a thermodynamic limit.

Set all bonds from site 0 positive by switching spins. Every remaining
sign is free, including every gauge-invariant choice of fundamental
triangle products. For each fixed profile D and S are constant, so
minimizing the width exactly minimizes ρ. [signs.cpp](signs.cpp) updates
the cube in Gray order. A second implementation in the replay rebuilds
the values in binary order, fixing the opposite end spin. All its
floating-point products and sums are exact integers below 2⁵³.

| n | s | K | Minimum width | Tied signings | Minimum ρ |
|---|---|---|---|---|---|
| 7 | 0 | 4.511 | 84634 | 64 | 7.983840 |
| 7 | 2 | 7.659 | 9642 | 2 | 4.989481 |
| 7 | 5 | 11.994 | 2668 | 2 | 3.773652 |
| 8 | 0 | 4.678 | 87776 | 96 | 8.323471 |
| 8 | 2 | 8.934 | 10484 | 2 | 5.208024 |
| 8 | 5 | 14.824 | 2998 | 2 | 3.987538 |

Total 3 × (2¹⁵ + 2²¹) = 6,389,760 switching classes across six profiles.
[signs.txt](signs.txt) stores n, profile index, count, width, winning
bit mask and ties. Bit positions run over lexicographic pairs excluding
site 0, with a set bit indicating a negative sign.

## Releasing all amplitudes

[attack.py](attack.py) makes 368 seeded SLSQP attempts, starting from
jittered Fibonacci profiles or independent log-uniform magnitudes with
random signs. It maximizes S/√t under a unit box with free offset,
load ceilings Dᵢ ≤ t (alternately tilted by up to 3.8%), and a minimum
squared cut. Four schedules use free participation, K ≤ 11.9, K ≥ 13,
or ℓ+H/2 ≤ 1/12.1 in normalized units. These are search targets.
Final iterates are treated as proposals regardless of convergence.

We also perturb each output along the starting direction by 1% of its
largest magnitude. Each proposal is scaled to maximum magnitude 10000,
rounded, recentered and rescored. Retention requires distinct absolute
row profiles and n times the least nontrivial squared cut divided by S
at least one. The cut prevents a tiny bridge from dominating this search.
[candidates.jsonl](candidates.jsonl) keeps the best per size, stage and
concentration category. The replay checks both positive and negative
triangle products, all cuts, moments and every physical flip. Category
"outside" means ℓ+H/2 < 1/12, regardless of size or other exclusions.

| n | Best retained ρ | Stage | K | Scaled cut | Fourth bound | Sixth bound |
|---|---|---|---|---|---|---|
| 7 | 2.354434 | optimized | 12.809 | 1.990 | 1.894045 | 1.942655 |
| 8 | 2.029124 | perturbed | 12.780 | 1.985 | 1.821862 | 1.958380 |
| 9 | 2.270447 | perturbed | 16.460 | 1.836 | 1.755205 | 1.916475 |
| 10 | 2.030385 | perturbed | 15.921 | 1.985 | 1.645675 | 1.884285 |

These are feasible examples, with no claim of global optimality. For the
closest retained example, Lean also computes the eight loads and checks
all 128 antipodal representatives directly using `decide +kernel` in
`Eight.endpoints` and `Eight.ranges`. Its score is exactly
47444794704384/23381915185225. At nine and ten, the
fourth bound from test 2 falls below 16/9.

### A second test from the sixth moment

To probe this slack, reweight the inputs by g⁴. For any nonnegative
weights q and any signal bounded by |g+c| ≤ R, the weighted variance
is at most R². Indeed, subtracting the weighted mean minimizes the
weighted squared error over all shifts. Lean's `weighted_range` proves
the inequality after clearing denominators, without graph hypotheses.
With raw unnormalized moments Mⱼ = ∑ₓ g(x)ʲ this yields

    ρ ≥ (4D/S²) (M₆/M₄ − (M₅/M₄)²).

The last column reports this test. It rules out all 32 retained proposals
individually by integer arithmetic. The smallest bound is 1.884285.
This diagnostic was chosen after seeing the candidates. It gives no
uniform guarantee for the rest of the search space. A strict winner
must pass both moment tests at once.

## Replay

Run from this directory. The default replay needs only Python 3. The
independent census uses NumPy. Regeneration used NumPy 2.3.5 and SciPy
1.17.0. Rerunning the optimizer can give different candidates.

```sh
export OPENBLAS_NUM_THREADS=1
python3 replay.py
python3 replay.py --census --retained
tmp=$(mktemp -d)
g++ -std=c++17 -Wall -O3 signs.cpp -o "$tmp/signs"
python3 attack.py profiles | "$tmp/signs" > "$tmp/signs.txt"
diff -u signs.txt "$tmp/signs.txt"
python3 attack.py > "$tmp/candidates.jsonl"
cp replay.py "$tmp/"
(cd "$tmp" && python3 replay.py)
```

OpenAI Codex assisted with the mathematics, formalization, experiments and text.
