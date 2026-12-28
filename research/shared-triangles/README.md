# Three shared triangles with real amplitudes

Let V be uniform variance, M the largest expected squared half-difference
under a single physical bit flip, and ρ = 4M/V². Require V > 0 and
|f| ≤ 1 on the whole cube. Lower scores are better.

**For three weighted triangle gates, every genuine overlap in these
layouts scores strictly above 16/9.** The minimum comes from keeping just
one triangle. This result allows arbitrary signs on all nine terms.

| Model | Conclusion | Evidence |
| --- | --- | --- |
| One real amplitude per triangle, independent signs, arbitrary channel orientations | ρ ≥ 16/9, strict with two or more active faces | Lean |
| One channel product per geometric edge, up to seven edges on five sites, independent real weights | ρ ≥ 16/9 | Analytical argument below |
| Full real 2×2 coefficient block on each edge of these layouts | Lowest replayed score 16/9 | Numerical search, no global guarantee |

## Geometry and gates

Each site has two independent signs x,y. Its two channels (x+y)/2 and
(x−y)/2 send x through opposite selector states. A face (0,i,j) uses
one channel product on each of its three edges. The two edges meeting at
any site request opposite states there. At most one product per face
can fire. Each product has its own sign. A face magnitude is nonnegative
because reversing all its edge signs absorbs a negative amplitude.

| Layout | Three faces | Physical signs |
| --- | --- | ---: |
| Book | 012, 013, 014 | 10 |
| Fan | 012, 023, 034 | 10 |
| Tetrahedral faces | 012, 023, 031 | 8 |

The tetrahedral case in Lean uses one extra unused pair. This preserves
variance and the maximum influence. Each layout has a common site 0 and
three distinct edges opposite 0. Swapping the two channels at any site
is a sign flip of its second input. We can therefore fix the first request
at every site, leaving 16, 16 and 32 relative orientations. This change
of coordinates explains the normalization used in the formal statements.

[explore.py](explore.py) checks the fan and tetrahedral face lists against
two explicit planar Delaunay triangulations. The first is a convex pentagon.
The second has one interior point. The book is a separate combinatorial
control because a planar triangulation has at most two faces per edge.
Point coordinates choose the graph only. The optimization imposes no
distance law. See the [CGAL definition](https://doc.cgal.org/Manual/latest/doc_html/cgal_manual/Mesh_2/Chapter_main.html).

## Lean proof

[SharedTriangles.lean](../../math/OpenRecursionMath/SharedTriangles.lean)
expands a signed face into twelve physical Walsh coefficients. Four have
no hub bit. Every coefficient has magnitude 1/4, giving total squared
mass 3/4 and mass away from the hub 1/4. The common coefficient space
adds repeated physical edges before squaring.

[TriangleNetwork.lean](../../math/OpenRecursionMath/TriangleNetwork.lean)
proves the following steps.

1. **Find a simultaneous contact.** The three readiness lemmas certify a
   selector setting with one active product per face on three distinct
   edges. For the remaining first signs these products are pairwise
   orthogonal signed characters U,W,Z. If they could never agree,
   UW + UZ + WZ would be −1 everywhere, contradicting its zero mean.
   Either all positive or all negative suffices. Thus the exact box
   condition is a+b+c ≤ 1 for the three magnitudes.
2. **Bound the variance.** Convexity of the square with any spare weight
   on zero gives V ≤ 3/4. Away from site 0 the same argument gives at
   most 1/4. Every remaining coefficient contributes to at least one
   hub-bit influence, so V ≤ 1/4 + 2M.
3. **Combine two lower bounds.** Degree two gives total influence 2V,
   hence M ≥ V/5 on ten bits. This more than suffices up to V = 3/8.
   From 3/8 to 3/4 the hub bound gives M ≥ (V−1/4)/2 ≥ 4V²/9.
   Equality in the score requires V = 3/4.
4. **Exclude equality for a mixture.** Equality in square convexity
   forces all positive-weight faces to agree coefficient by coefficient.
   Their distinct private edges contradict this. Hence two positive
   magnitudes already force strict deterioration. With only one unit
   face the twelve coefficients give V = 3/4 and M = 1/4.

The formal entry points are `Blend.bounded_iff`, `Blend.floor` and
`Blend.strict`. They take `Ready`, supplied by `book_ready`, `fan_ready`
and `tet_ready`. The strict theorem explicitly requires two positive
magnitudes with different private edges. [Examples](../../math/Examples.lean)
uses the fan with arbitrary signs and the 2:3:5 blend. No numerical
search output is imported into Lean.

## Independent edge amplitudes on a simple graph

This separate proof allows a different weight on every edge. Each site
pair can use only one channel product, so there are no duplicate slots.
It applies to any simple graph with at most seven edges on at most five
sites. It neither assumes nor requires the triangle gate decomposition.

Write xₑ for each magnitude, S = ∑ xₑ² and D for the largest sum of
incident squared magnitudes. Expansion gives V = S/4 and M = D/8.
It suffices to show S ≤ (3/√2)√D.

Two edges conflict when they request opposite channels at a shared
site. Each xₑ ≤ 1. Any two nonconflicting edges satisfy xₑ+xᵤ ≤ 1.
Indeed, fix selectors activating both. The two edge characters U,W
are orthogonal. Multiply the bounded function by U and W with signs
matching the coefficients and add the expectations. The absolute
sum of the two signed characters has mean one, proving the bound
regardless of the other active products.

Choose a uniform threshold t in (0,1/2). Round each x to a label L
equal to 0 for x < t, 1 for x > 1−t, and 1/2 otherwise. Then E[L] = x,
and every edge labeled 1 conflicts with every other positive edge.
Below we bound ∑ Lₑ xₑ for every rounding. Taking its expectation gives S.

* **No ones.** Cauchy gives at most √(7S)/2. Since 2S ≤ 5D this is at
  most √(35D/8), strictly below the target for D > 0.
* **One one.** All halves meet the unit edge. Split its label evenly
  between its two endpoint stars. If k and l halves meet the respective
  endpoints, Cauchy on each star gives at most
  (√(1+k)+√(1+l))√D/2 ≤ 2√D since k+l ≤ 6.
* **Two ones.** They meet at a site with opposite requests. No third
  edge there can conflict with both. The only possible half joins the
  other two endpoints. The bound is (√2+1/2)√D.
* **Three ones.** They must be a triangle by the preceding argument.
  No other positive edge is possible. Summing its three site loads gives
  at most 3D, counting each squared weight twice. Cauchy gives the target.

Thus merely untying the seven weights, while keeping one channel choice
per site pair, cannot improve the score. The general multi-channel case
is still open in this analysis.

## Independent attacks and quantum-inspired starts

[audit.py](audit.py) constructs the gates directly from physical signs,
with no Lean mask or selector certificates. It checks every relative
orientation and all 512 edge-sign choices for each. Alignment was found
in all 32,768 signed configurations. In 192 tetrahedral cases only
negative alignment reaches magnitude three. This catches the error of
testing the positive maximum alone. The audit then computes variance
and every influence by exact vertex flips for magnitudes (2,3,5)/10.

| Layout | Signed configurations | Minimum for (2,3,5)/10 |
| --- | ---: | ---: |
| Book | 8,192 | 1725/484 |
| Fan | 8,192 | 5900/1521 |
| Tetrahedral | 16,384 | 6300/1681 |

[explore.py](explore.py) releases all four physical cross-coefficients
per site pair. There are 28 parameters for the book and fan and 24 for
the tetrahedron. It uses SLSQP to maximize V/√M with explicit box and
bit-influence constraints. Each layout has one triangle control, 24
random starts and 24 starts with coefficients −cos(θᵢ−θⱼ), the planar
spin-singlet correlation formula. See the [two-spin calculation](https://www.kitp.ucsb.edu/sites/default/files/users/mpaf/ps5_sol_4.pdf).
This is a way of choosing initial coefficients. It claims neither a
joint many-body singlet state nor a quantum advantage. The optimizer
can move away from the initial angular structure.

Every initial and returned vector is rounded to integers after scaling
its largest magnitude to 100,000. We then divide by its exact Boolean
supremum and recompute variance and peak by direct flips. The replayed
scores are exact for the rounded vectors. Of 147 starts, 129 reported
optimizer success. The other 18 returned candidates are also replayed.
The best replayed score was 16/9 overall and 2 among the singlet starts
and their descendants. This is a heuristic attack. A different coefficient
vector or a smaller change than the replay precision could improve it.

If one replaces the scalar supremum with a supremum over unit vectors
and dot products, collinear vectors reproduce every scalar sign choice.
This enlarged supremum can only make the box constraint stronger for a
fixed polynomial. Restricting the input distribution to correlated bits
would instead change the variance and influence problem.

## Replay

From the repository root, with Lean 4.19.0, Python, NumPy and SciPy installed,
run the following. The recorded environment used NumPy 2.3.5 and SciPy 1.17.0.

```sh
bash scripts/check.sh math
cd research/shared-triangles
python3 audit.py
OPENBLAS_NUM_THREADS=1 python3 explore.py
```

[replay.txt](replay.txt) includes the integer audit followed by the layout,
initialization family, number of successful solves and best replayed score
as a fraction and decimal. Optimizer trajectories may vary by platform.
OpenAI Codex assisted with the proofs, experiments and exposition.
