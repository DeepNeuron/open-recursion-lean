# Open Recursion Lean

Can four reports look independent when just two sources take turns writing them?
For four seats labelled `0,1,2,3` and `0,1,0,1`, all three adjacent pairs
disagree in both cases. Yet only the first group has at least three distinct
sources. [PARALLAX-034](OpenRecursion/Parallax/Discovery.lean) proves that
the adjacent comparisons alone cannot decide that question. It also gives
one additional Boolean disclosure that always suffices in this model.

```lean
import OpenRecursion.Parallax.Discovery

open OpenRecursion.P034.Discovery

example : old ⟨0, 1, 2, 3⟩ = old ⟨0, 1, 0, 1⟩ := by decide
example (w : World) : decode (old w) (disclose (old w) (fresh w)) = qualifies w :=
  sufficient w
```

The disclosure can combine comparisons. One output bit need not cost one
pairwise query. The model assumes known source identities and says nothing
about whether a real source told the truth.

## Use from another Lean project

For Lean 4.19.0, add this dependency to `lakefile.toml` and run `lake update`.
Commit your manifest to pin the resolved revision.

```toml
[[require]]
name = "open-recursion-lean"
git = "https://github.com/DeepNeuron/open-recursion-lean.git"
rev = "main"
```

Import `OpenRecursion` for the standard library proofs. No third-party
packages are required. See [Examples.lean](Examples.lean) for a small
consumer. Two optional builds keep the larger computations and Mathlib
dependencies out of the default build.

| Import | Contents |
| --- | --- |
| `OpenRecursion` | 19 modules covering accountability, resources, representation, allocation and evidence |
| `Certificates` | Six computationally intensive finite experiments from PARALLAX-022 through 027 |
| `OpenRecursionMath` | 25 Mathlib modules including Boolean influence and signed interactions, in the [math package](math) |

For the Mathlib package use a separate dependency entry in your Lake project.

```toml
[[require]]
name = "open-recursion-math"
git = "https://github.com/DeepNeuron/open-recursion-lean.git"
rev = "main"
subDir = "math"
```

```lean
import OpenRecursionMath
#check OpenRecursion.Math.Coherence.captured
#print axioms OpenRecursion.Math.Orbit.cover
```

## What to read

| Start here | What it covers |
| --- | --- |
| [PARALLAX-022 to 027](Certificates) and [028 to 034](OpenRecursion/Parallax) | Which observations identify a property, finite experiments, allocation and independence |
| [CIP-001](OpenRecursion/CIP001/Authority.lean) through [CIP-006](OpenRecursion/CIP006/Opportunity.lean) | Conditions for accountability, history, unresolved findings, capture, independent review and opportunity |
| [GAIA](OpenRecursion/Gaia) and [Boundary](OpenRecursion/Boundary.lean) | Finite resource and representability models |
| [MATH-002 through 006](math/OpenRecursionMath) | Moment bounds, concentration, overlap and representation-dependent influence |
| [Conformance checks](Checks) | 204 author-written examples in six suites, outside the library import |
| [MATH-001](extras/math001) | Separate Lean 4.33.0 experiment on the Aaronson–Ambainis butterfly construction |

The mathematical modules prove individual steps under stated hypotheses.
They do not establish the full Aaronson–Ambainis or Song–Yue conjectures,
validate the search programs, or certify empirical benchmark results.

## Fourth-order escape on 8q bits

For any positive integer `q`, average `q` copies of the following function on
disjoint sets of eight signs. The same parameter `t` is used in every copy.

```text
(x₀x₁ + x₂x₃ + x₄x₅ + x₆x₇ + t(x₀x₃ − x₁x₂)) / 4
```

[Walsh.lean](math/OpenRecursionMath/Walsh.lean) pairs summands by a bit flip
and applies the existing Parseval lemma to distinct masks.
[QuarticEscape.lean](math/OpenRecursionMath/QuarticEscape.lean) uses six masks
per copy. Only the local masks and coordinate positions need finite checks.
The proof never lists the vertices of the cube.

With uniform variance `V`, half-difference influence and its maximum `M`,
the formulas are `V = (1 + t²/2)/(4q)` and `M = (1 + t²)/(4q)²`.
For `|t| ≤ 1` the path stays in the box and preserves every original contact.
Every coordinate has positive influence. The ratio `ρ = 4M/V²` satisfies
`ρ(0) − ρ(t) = t⁴/(1 + t²/2)²`, so `ρ(1) = 32/9` for every copy count.
This is a result about one direction. Increasing `q` alone cannot drive the
ratio to zero.

```lean
import OpenRecursionMath.QuarticEscape
open OpenRecursion.Math.QuarticEscape

#check value_eq
#check fourth_order_escape
example : ratio (q := 1000) (by decide) 1 = 32/9 := endpoint _
```

The [original eight-bit calculation](https://github.com/DeepNeuron/open-recursion-lean/blob/549aa365a15ddcac7bc987d576363ce373aabbe4/research/contact-geometry/FourthOrder.lean)
uses integer vertices. The new proof starts directly from Boolean functions
and is independent of that calculation.

## Can overlapping triangles improve on 16/9?

[Triangle](math/OpenRecursionMath/Triangle.lean) proves the six-bit ratio
and its invariance under disjoint averaging. [TriangleHierarchy](math/OpenRecursionMath/TriangleHierarchy.lean)
proves strict deterioration with depth when all branches share the same
continuation. [Exclusive](math/OpenRecursionMath/Exclusive.lean) bounds
a wider class of weighted routes whose site requests conflict pairwise.

The [proof and independent audit](research/triangle-hierarchy) explain the
single-use assumption and test a family that deliberately violates it.

## Can cancellation lower the score?

[Interference](math/OpenRecursionMath/Interference.lean) proves that any
bounded real quadratic using only cross-pair edges on three sign pairs
has ρ ≥ 16/9 when its variance is positive. A four-cycle allows genuine
cancellation, yet its score is at least 2. The latter bound holds for
any bipartite quadratic with four signs on one side, allowing zero weights.

The [proof guide and independent searches](research/controlled-interference)
cover half-weight channel products and equal-magnitude signed graphs.
The general real-weight problem remains open in this analysis.

## Three triangles with shared edges

[SharedTriangles](math/OpenRecursionMath/SharedTriangles.lean) and
[TriangleNetwork](math/OpenRecursionMath/TriangleNetwork.lean) allow a
real amplitude per triangle and independent signs on all nine terms.
On a book, pentagon fan or three faces of a tetrahedron, boundedness
forces the sum of absolute amplitudes to be at most one. Two or more
nonzero copies give a score strictly above 16/9.

The [derivation and replay](research/shared-triangles) also cover a
separate single-channel model with independently weighted edges, and
a numerical search on larger supports.

## Closed surfaces and frustrated cycles

Orienting the triangular faces puts one independent channel amplitude
on each directed edge. [SurfaceMatching](math/OpenRecursionMath/SurfaceMatching.lean)
proves a 16/9 floor in this tetrahedral cut model. Equality requires
an unused site. It also proves how symmetric weights split into two
independent layers.

The [closed surface experiments](research/closed-surfaces) compare the
tetrahedron, octahedron, icosahedron and two torus meshes. They include
equal-magnitude sign certificates, optimized real weights, a global sign
twist, local defects and direct replay on up to 24 physical bits.

## Coupled octahedral lattices

For octahedra joined at opposite corners, a conditional maximum at each
terminal parity gives a 16/9 bound even on twisted cycles. Lean verifies
the [certificate transfer and work balance](math/OpenRecursionMath/LatticeBound.lean).
The [integer cone computation and experiments](research/dynamic-lattices)
supply the local certificates outside Lean. A corrected parity bound covers
adjacent corners on rings of length at least four. Direct 20-bit replay checks
28 snapshots.

## Recurrent twisted rings

[Recurrent](math/OpenRecursionMath/Recurrent.lean) proves that matching
endpoints keep nonlinear matrix feedback quadratic at every finite tick.
Unrestricted transport realizes any target matrix in two ticks. A planted
two-ring control attains 16/9.

For all six-sign pair quadratics with a free offset, an
[exact polytope traversal](research/recurrent-rings) gives 26 vertex orbits.
The original load-table proof assumes coverage. [Paper I](research/paper-one)
now discharges that assumption in Lean via finite direction certificates,
classifies all 960 optimizers and proves linear stability, including the
offset. Its finite tests use `native_decide`. Larger rings remain
computational experiments.

## Two-site gluing

[Paper I.1](research/two-site) extends the floor to any finite collection
of six-sign pages sharing the same two sites and otherwise disjoint.
The conditional half-ranges give a sharp penalty when the pages favor
incompatible terminal parities. Lean proves the result on the physical
cube, including the shared edge and constant. Changing separators and
larger pages remain open here.

## Moving separators

[Paper I.2](research/moving) proves the same sharp floor on arbitrary finite
paths of six-sign pages with disjoint incoming and outgoing pairs. Consecutive
pages may both contribute to a shared edge. A variable price at each site
yields a quantitative penalty for asymmetric conditional suffix ranges.
Overlapping consecutive separators, loops and branching lie outside this proof.

[Paper I.3](research/closing) closes the two-sign path into a ring. A
single orientation bit decides whether a path with matching endpoint
products lifts to a closed assignment. The score is at least 16/9 for
arbitrary pages at lengths ≥ 400, and for weighted directed gates at
every length ≥ 3. A three-page example doubles its maximum absolute
value upon opening and attains 16/9 closed. The general short-ring
problem remains open.

[Paper I.4](research/debt) lowers the sufficient length from 400 to 280.
For arbitrary interactions solely between neighboring pairs the sharp
floor is 2 at every length ≥ 4. A signed permutation accounts for the
extra link on an odd ring. The proof gives necessary energy conditions
for mixed interactions. The general case at lengths 3–279 remains open.

## Irreducible collective order

For connected signed-transitive quadratic interactions the sharp scores
are 864/343 on seven signs and 2 on eight. An asymmetric exclusion near
the triangle applies with any number of extra signs. Weak bridges still
let connected scores approach 16/9. The [proof guide and experiments](research/collective-order)
distinguish exact enumerations, [Lean implications](math/OpenRecursionMath/Collective.lean)
and searches. General asymmetric connected interactions remain open.

## Disorder and geometric frustration

On up to nine signs, beating 16/9 requires more than twelve effective
edges, measured by the inverse participation ratio of squared weights.
On seven and eight fully active signs the exclusion is strict. The
[Lean proof](math/OpenRecursionMath/Disorder.lean) takes the graph moment
and row identities as inputs. See the [derivation and experiments](research/anisotropic-disorder)
for the stronger two-step criterion and the remaining cases.

## Check a checkout

With Git, elan, Bash and Python 3 installed, run these from the repository root.

```bash
lake build                         # default library
bash scripts/check.sh              # source map, library, 204 checks and examples
bash scripts/check.sh certificates # optional kernel reductions, serial by default
bash scripts/check.sh math         # optional Mathlib cache, build and examples
```

MATH-001 has its own toolchain and an external PSI dependency, so it is
outside the root build. To reproduce it on Linux, prepare the pinned checkout
with its Mathlib cache, then run the original checker from its directory.

```bash
cd extras/math001
psi=$(mktemp -d)
git clone https://github.com/physical-superintelligence/aaronson-ambainis.git "$psi"
git -C "$psi" checkout --detach 2a6ceaef872ae993708950f951989134084b851a
(cd "$psi" && lake exe cache get)
bash check-lean.sh "$psi" --small
```

See the [upstream experiment](https://github.com/DeepNeuron/open-recursion/tree/871c1ccf9add92f913ce7758789cfe4d17a4d720/research/parallax/math001)
for the reduced import graph used by `--small` and the negative control.

## Provenance

The original collection was extracted from [DeepNeuron/open-recursion at 871c1ccf9add](https://github.com/DeepNeuron/open-recursion/tree/871c1ccf9add92f913ce7758789cfe4d17a4d720).
[The source map](sources.json) records original paths, destination modules
and SHA-256 digests of both versions. New modules developed in this repository
are recorded separately under `local_files` with their own digests. Imports, outer namespaces and two unused binder names changed
to let independently developed modules coexist. PARALLAX files that depend
on one another share the first experiment's namespace. MATH-001 sources and
scripts are unchanged. The upstream repository retains experiment reports,
attributions and research context. Distributed under [Apache 2.0](LICENSE).
