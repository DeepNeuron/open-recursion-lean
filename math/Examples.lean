import OpenRecursionMath

#check OpenRecursion.Math.Coherence.captured
#print axioms OpenRecursion.Math.Orbit.cover

open OpenRecursion.Math.QuarticEscape
open OpenRecursion.Math.Walsh

-- The original eight-bit endpoint and a larger instance use the same proof.
example : ratio (q := 1) (by decide) 1 = 32/9 := endpoint _
example : ratio (q := 1000) (by decide) 1 = 32/9 := endpoint _

-- A negative interior parameter and a coordinate outside the perturbed half.
example {q : ℕ} (hq : 0 < q) : ratio hq (-1/2) < ratio hq 0 :=
  (fourth_order_escape hq _ (by norm_num) (by norm_num) (by norm_num)).2.2.2.2

example {q : ℕ} (r : Fin q) (t : ℝ) :
    influence (value q t) (r, 7) = 1 / (4 * (q : ℝ))^2 := by
  rw [influence_formula, if_neg (by decide)]

#print axioms fourth_order_escape
#print axioms endpoint
#print axioms degree_two

namespace TriangleChecks
open OpenRecursion.Math

example : Triangle.ratio (k := 4) (by decide) = 16/9 := (Triangle.triangle (k := 4) (by decide)).2.1
example : TriangleHierarchy.ratio (h := 1) (by decide) = 16/9 := by
  rw [TriangleHierarchy.ratio_formula]; norm_num
example : TriangleHierarchy.ratio (h := 2) (by decide) = 256/27 := by
  rw [TriangleHierarchy.ratio_formula]; norm_num
example : TriangleHierarchy.ratio (h := 3) (by decide) = 256/9 := by
  rw [TriangleHierarchy.ratio_formula]; norm_num
example {h : ℕ} (hh : 0 < h) :
    16/9 < TriangleHierarchy.ratio (Nat.succ_pos h) :=
  lt_of_le_of_lt (TriangleHierarchy.floor hh) (TriangleHierarchy.grows hh)

-- Two routes sharing all three sites, disagreeing at one of them.
def plan : Exclusive.Plan (Fin 3) Bool where
  sites _ := Finset.univ
  side k i := if i = 0 then k else false
  clash := by
    intro k l h
    exact ⟨0, Finset.mem_univ _, Finset.mem_univ _, by simpa using h⟩

example (w : Bool → ℝ) (hw : ∀ k, |w k| ≤ 1) (M : ℝ) (hm : 0 ≤ M)
    (mx : ∀ i, influence (Exclusive.value plan w) i ≤ M)
    (hv : 0 < variance (Exclusive.value plan w)) :
    9/4 ≤ 3^2*M / (variance (Exclusive.value plan w))^2 := by
  have h := Exclusive.weighted plan w 3 M (by norm_num)
    (fun _ => ⟨0, Finset.mem_univ _⟩) (by simp [plan]) hw hv hm mx
  norm_num at h ⊢
  exact h

#print axioms Triangle.triangle
#print axioms TriangleHierarchy.expansion
#print axioms TriangleHierarchy.degree
#print axioms TriangleHierarchy.ratio_formula
#print axioms TriangleHierarchy.grows
#print axioms Exclusive.obstruction
#print axioms Exclusive.weighted
end TriangleChecks

namespace SignedChecks
open OpenRecursion.Math.Interference

-- Four sites around a cycle, grouped by the two sides of the bipartition.
example (b : Fin 4 → Row → ℝ) (box : ∀ x, |bilinear b x| ≤ 1)
    (hv : 0 < variance (bilinear b)) :
    16/9 < 4 * topBit b / (variance (bilinear b))^2 :=
  lt_of_lt_of_le (by norm_num : (16:ℝ)/9 < 2) (cycle_bound b box hv)

-- One frustrated cycle has constant absolute value. Reversing its
-- negative edge violates the box at the all-positive input.
noncomputable def loopValue (x y z w t : ℝ) := (x*y + y*z + z*w + t*w*x)/2

example (x y z w : Bool) :
    |loopValue (sign x) (sign y) (sign z) (sign w) (-1)| = 1 := by
  cases x <;> cases y <;> cases z <;> cases w <;> norm_num [loopValue, sign]

example : 1 < |loopValue 1 1 1 1 1| := by norm_num [loopValue]

#print axioms six_bit_bound
#print axioms cycle_bound
end SignedChecks

namespace NetworkChecks
open OpenRecursion.Math.SharedTriangles

-- Arbitrary signed products on the three faces of a pentagon fan.
example (a b c d : Bool) (r s t : Polarity) :
    let f : Blend := ⟨fan a b c d, r, s, t, 2/10, 3/10, 5/10,
      by norm_num, by norm_num, by norm_num⟩
    0 < variance f.value →
    16/9 < 4*f.peak / (variance f.value)^2 := by
  intro f hv
  have box := (f.bounded_iff (fan_ready a b c d)).mpr (by norm_num [f])
  exact f.strict (fan_ready a b c d) box hv
    (.inl ⟨by norm_num [f], by norm_num [f],
      by simp [f, fan, edge, ends]; decide⟩)

#print axioms book_ready
#print axioms fan_ready
#print axioms tet_ready
#print axioms Blend.budget
#print axioms Blend.bounded_iff
#print axioms Blend.floor
#print axioms Blend.strict
end NetworkChecks

namespace SurfaceChecks
open OpenRecursion.Math.SurfaceMatching

example (w : V → V → ℝ) (box : Box w) (diag : ∀ i, w i i = 0)
    (D : ℝ) (cap : ∀ i, load (mag w) i ≤ D) (pos : 0 < energy (mag w))
    (live : ∀ i, 0 < load (mag w) i) :
    16/9 < 8*D / (energy (mag w))^2 := by
  obtain ⟨le,eq⟩ := tetra_cut w box diag D cap pos
  refine lt_of_le_of_ne le fun e => ?_
  obtain ⟨i,h⟩ := eq e.symm
  exact (live i).ne' h

#print axioms fractional
#print axioms tetra_cut
#print axioms symmetric_split
#print axioms robust_cut
#print axioms twelve_site_gap
end SurfaceChecks

namespace LatticeChecks
open OpenRecursion.Math.LatticeBound

#print axioms allocate
#print axioms combine
#print axioms simultaneous
#print axioms average
#print axioms network
#print axioms pair
#print axioms cycle_budget
#print axioms midpoint

end LatticeChecks

namespace RecurrentChecks
open OpenRecursion.Math.Recurrent

#print axioms transport
#print axioms endpoint
#print axioms readout
#print axioms checked
#print axioms fee_budget
#print axioms vertex
#print axioms score
#print axioms two_ticks
#print axioms planted_eq
#print axioms attained

end RecurrentChecks

namespace CollectiveChecks
open OpenRecursion.Math.Collective

#print axioms checked
#print axioms rational_bound
#print axioms convex_energy
#print axioms seven_bound
#print axioms eight_bound
#print axioms seven_certificate
#print axioms eight_certificate
#print axioms separation
#print axioms near_triangle
#print axioms OpenRecursion.Math.Collective.join
#print axioms bridge

end CollectiveChecks

namespace DisorderChecks
open OpenRecursion.Math.Disorder

#print axioms weighted_range
#print axioms OpenRecursion.Math.Disorder.moment
#print axioms OpenRecursion.Math.Disorder.peak
#print axioms envelope
#print axioms OpenRecursion.Math.Disorder.expand
#print axioms even_gap
#print axioms absolute_row
#print axioms row_bound
#print axioms concentration
#print axioms OpenRecursion.Math.Disorder.obstruction
#print axioms Eight.endpoints
#print axioms Eight.ranges

end DisorderChecks

namespace PaperOneChecks
open OpenRecursion.Math.Six

#check OpenRecursion.Math.Six.sum_roots
#check OpenRecursion.Math.Six.bound
#check OpenRecursion.Math.Six.exactly_960
#check OpenRecursion.Math.Six.score_stable
end PaperOneChecks

namespace TwoSiteChecks
open OpenRecursion.Math.Glue

#check no_escape
#check OpenRecursion.Math.Glue.endpoint
#check OpenRecursion.Math.Glue.quantitative
#check frustration
#check penalty_sharp
#check escape_cost

-- The last page has no intermediate cuts. Independently alter the center,
-- remove a destination and damage the initial frame.
private def samplePage := batch8[51]?.getD ""
example : trial 233 samplePage = true := by native_decide
example : trial 232 samplePage = false := by native_decide
example : trial 233 (samplePage.trim.dropRight 8) = false := by native_decide
example : trial 233 ("0 " ++ samplePage) = false := by native_decide
example : (∀ t, |output gatePage t| ≤ 1) ∧ excess gatePage = 1 ∧
    L gatePage + gap * excess gatePage = 3 := penalty_sharp
end TwoSiteChecks

namespace MovingChecks
open OpenRecursion.Math.Move

#check obstruction
#check quantitative
#check no_escape
#check unpriced_fails
#check active_bounded
#check active_score
#check sharp

-- Check the correct center and three separate corruptions.
private def sample := batch11[178]?.getD ""
example : trial 637 sample = true := by native_decide
example : trial 636 sample = false := by native_decide
example : trial 637 (sample.trim.dropRight 8) = false := by native_decide
example : trial 637 ("0 " ++ sample) = false := by native_decide
end MovingChecks

section ClosingChecks
open OpenRecursion.Math.Loop
#check lift_iff
#check holonomy
#check odd_twist
#check ring_budget
#check quantitative_ring
#check long_ring
#check escape_requires_gap
#check Gates.directed
#check sharp_ring
#check open_trio
#print axioms long_ring
#print axioms sharp_ring
end ClosingChecks

section DebtChecks
open OpenRecursion.Math.Debt
#check short_ring
#check opening_debt
#check evenLayout
#check oddLayout
#check main_estimate
#check cross_floor
#check private_bonds
#check residual
#check share
#check spoke_bound
#check cross_tight
#check private_control
#print axioms short_ring
#print axioms cross_floor
#print axioms residual

-- The two ends of a real seam must stay apart for each responding pair.
example : ¬ Apart (0 : Fin 3) 1 0 1 := by simp [Apart]
example : Apart (0 : Fin 3) 1 1 2 := by simp [Apart]
end DebtChecks
