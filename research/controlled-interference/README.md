# Can signed interference improve on 16/9?

Use independent uniform signs. Write V for variance and M for the largest
expected squared half-difference under a single bit flip. We minimize
ρ = 4M/V² for homogeneous quadratics with |f| ≤ 1 and V > 0.

**Cancellation can enforce the box.** For example, take

    f = (x₀x₁ + x₁x₂ + x₂x₃ − x₃x₀)/2.

The four signed products multiply to −1. Exactly one or three are negative,
so |f| = 1 everywhere. Changing the minus to a plus gives 2 on all ones.
The signed example has V = 1 and M = 1/2. Its score is 2, above 16/9.

| Allowed interactions | Minimum | Evidence |
| --- | ---: | --- |
| All twelve cross-pair coefficients on three sign pairs, real | 16/9 | Lean lower bound and the [triangle](../../math/OpenRecursionMath/Triangle.lean) |
| Four pairs around a cycle, real, no diagonals | 2 | Lean lower bound and the displayed witness |
| Four pairs, including diagonals, channel weights 0 or ±1/2 | 2 | Two exact searches |
| Any finite number of pairs, channel weights 0 or ±1/2 | 16/9 | Counting argument below plus the four-pair search |
| Up to 11 signs, any support, common nonzero magnitude | 16/9 across this range | Signed graph search |

The finite searches are independent of the Lean proofs. These results leave
room for unequal amplitudes on nonbipartite graphs beyond the three-pair
model. They do not resolve the general Song–Yue question.

## What Lean proves

[Interference.lean](../../math/OpenRecursionMath/Interference.lean) uses the
same Walsh variance and bit influences as the earlier triangle theorem.

### Three sites

A site consists of two signs a,b. For fixed selector u = ab, the site
is (a,ua). Its channels (a+b)/2 and (a−b)/2 pass a on opposite settings.
Every real cross-pair quadratic becomes

    b₀ yz + b₁ zx + b₂ xy

on the three remaining signs x,y,z. Each bₖ ignores selector k. The four
possible product patterns, together with overall negation inside the
absolute value, give all eight patterns. Thus the sum of absolute
coefficients at every setting is at most 1.

View the eight selector settings as a cube. Each coefficient labels one
edge, since it agrees at the endpoints that differ in its ignored selector.
Let S be the sum of squared edge labels and Eₖ the sum in direction k.
Orthogonality gives V = S/4. The two influences at site k add to
(S − Eₖ)/4, hence S − Eₖ ≤ 8M.

* If S ≤ 3, sum the three inequalities to get 2S ≤ 24M. Thus ρ ≥ 16/9.
* If S > 3, choose an edge of largest absolute label from each even vertex.
  The four chosen magnitudes sum to at least S by the unit budgets.
  Two choices ending at the same odd vertex would give total at most 3.
  Hence these edges form a perfect matching. Every cube matching omits
  some direction k, as checked on the 81 choices in `missing`.
  In that direction Eₖ ≤ 4 − S by the remaining budgets. Therefore
  8M ≥ 2S − 4. For 3 < S ≤ 4 this gives ρ > 16/9.

The theorem `six_bit_bound` assumes only the box and positive variance
for this support. It covers arbitrary real coefficients, both signs and
zeros. The original gate uses one product per site pair with cyclic
plus/minus requests and attains the lower bound.

### Four-cycle and wider bipartite forms

Put opposite sites on the same side. Expanding both channels leaves a
matrix B with four physical signs on the right. The left side can have
any finite size. For each row let eᵢ be its squared Euclidean norm and
Aᵢ the mean absolute row projection on random right signs. Choosing the
left signs to agree with those projections gives ∑ Aᵢ ≤ 1.

The four-sign Khintchine inequality eᵢ ≤ 2Aᵢ² is proved directly.
For row (a,b,c,d) put p,q,r,s = |a+b|, |a−b|, |c+d|, |c−d|. Averaging
the four maxima between {p,q} and {r,s} gives Aᵢ. If p is largest their
sum is 2p+u+v with u = max(q,r), v = max(q,s). Then
p(u+v) ≥ r²+s² and (u+v)² ≥ 4q². The other cases follow by permutation.

Since eᵢ is a left influence, eᵢ ≤ M. Thus eᵢ ≤ √(2M) Aᵢ and
V = ∑ eᵢ ≤ √(2M). Lean uses an equivalent square completion to avoid
square roots. The theorem `cycle_bound` concludes ρ ≥ 2 on the actual
Boolean cube. The four-sign example above embeds by ignoring unused bits.

## Independent four-site attack

Use all six site pairs and all four channel choices per pair. Each of
24 slots has weight 0 or ±1/2. This is a fixed grid in channel coordinates.
Rescaling a low-amplitude function can leave the grid.

At each selector setting, twice the function is a signed sum on a simple
graph of active sites. Its second moment over the remaining signs equals
the edge count, so there can be at most four edges. With three edges the
sum is odd and its second moment rules out absolute value ≤ 1 everywhere.
With four it must always be ±2. Flipping a sign then changes the sum by a
multiple of four, forcing every degree even. The graph must be a four-cycle
with negative sign product. Conversely that cycle and every graph with at
most two edges satisfy the box.

For N nonzero slots, orthogonality gives V = N/16. Let Lᵢ count incident
slots at site i and Cᵢ sum products of the two local slot signs (zero if
absent) over each neighboring channel. Expanding the local half-sum and
half-difference gives bit influences (Lᵢ ± 2Cᵢ)/32. Hence

    D = maxᵢ (Lᵢ + 2|Cᵢ|),     ρ = 32D/N².

Both implementations discard supports with 16 max Lᵢ > N² since their
score must exceed 2. The zero function is excluded.

* [panel.cpp](panel.cpp) builds supports recursively, prunes partial graphs
  incompatible with any legal completion, checks cycle parity and computes D.
* [verify.py](verify.py) scans all 2²⁴ supports in batches, determines possible
  active graphs from all sign assignments, and checks all retained signings
  directly on 256 vertices. It computes variance and all eight influences
  by bit flips. A positive and negative control change a single cycle sign.

The programs agree on 318 candidate supports, 412,416 signings, 24,960
bounded survivors and 6,720 ties at 2. Among the ties 6,336 use all eight
physical bits. These counts are after pruning and include labeled symmetries.

## Extending the fixed grid to any number of sites

This part is a mathematical argument using the finite search above.

If some selector activates four products, freeze those four cycle sites.
Other selectors remain arbitrary. No outside product can fire, since all
four cycle edges survive. Flip just one cycle selector. Two untouched
cycle edges remain. Any new outside edge must meet the flipped site.
To complete the surviving two-edge path to a four-cycle, both extra edges
must connect its endpoints to a common vertex. An edge from the flipped
site to an outsider cannot do that. Thus neither setting at any cycle
site admits an outside neighbor. The four-site check applies.

Otherwise at most two products fire. Each is active one quarter of the
time, so N ≤ 8. Join compatible products in a graph. Pairwise compatibility
of three partial selector assignments implies joint compatibility, so
the graph is triangle-free. For e edges the degrees at each edge sum to
at most N. Summing gives ∑ deg² ≤ Ne, hence 4e² ≤ N²e. At least N(N−2)/4
pairs must therefore conflict. Site i accounts for at most ⌊Lᵢ²/4⌋
conflicts. As ∑ Lᵢ = 2N, we get max Lᵢ ≥ (N−2)/2. For N = 8, loads at
most 3 would give at most (2/3)∑ Lᵢ = 32/3 conflicts, short of 12.

Consequently D ≥ 1 for N ≤ 4, D ≥ 2 for N = 5,6, D ≥ 3 for N = 7,
and D ≥ 4 for N = 8. Substitution yields ρ ≥ 16/9. The average of two
disjoint triangles attains equality with N = 6 and D = 2.

## Equal-magnitude coefficients without pairing

[signed_graph.cpp](signed_graph.cpp) uses physical signs directly, with
one ternary coefficient per unordered pair. Include isolated vertices
to cover fewer signs. If E is the number of edges, D the maximum degree
and R the exact absolute maximum before scaling, the best allowed scaling
is 1/R. This gives V = E/R², M = D/R² and ρ = 4DR²/E².

Choose a maximum-degree vertex as 0, label its neighbors first and switch
their signs to make its edges positive. Orient every subsequent nonneighbor
so its first nonzero lower-triangular entry is positive. Among such
representations choose one with lexicographically least flattened lower
triangle. Two consecutive vertices in the same group must have ordered
prefixes on their common predecessors. Otherwise exchanging them decreases
the earlier row. Its new prefix already has the required orientation,
and later rows can be reoriented. The program imposes this necessary
condition only. Counts of ties are surviving representatives, not orbit counts.

The radius is at least D by the derivative at 0. It also dominates every
induced prefix radius by averaging over the remaining independent signs.
Adding a vertex changes a prefix value x to x ± y, so the larger absolute
value is |x|+|y|. Global sign reversal permits fixing the last sign.
With m vertices left, an edge upper bound is the smallest of the total
degree cap, current edges plus mD, and current edges plus all remaining
possible pairs. Prune only when 9D times the squared radius lower bound
exceeds four times the squared edge upper bound. Every surviving full
graph is recomputed on every input. A strict improvement prints the
matrix and exits with failure. Across the tested range the best score
was 16/9, also attained by padding the six-bit triangle.

## Replay

From the repository root with Lean 4.19, GCC, Python 3 and NumPy installed,
run the following. Keep assertions enabled. The searches are separate
from the Lean build. Compare the three search outputs with [replay.txt](replay.txt).

```sh
bash scripts/check.sh math
cd research/controlled-interference
g++ -O3 -std=c++17 panel.cpp -o /tmp/or-panel
/tmp/or-panel
python3 verify.py
g++ -O3 -std=c++17 signed_graph.cpp -o /tmp/or-graph
/tmp/or-graph
```

OpenAI Codex assisted with the proofs, programs and exposition.
