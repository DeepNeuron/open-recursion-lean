import OpenRecursionMath.MoveOrbit
namespace OpenRecursion.Math.Move
open Finset

def LocalTest := ∀ (s : Seed), 53 ≤ s.val → ∀ x b : X, Box rows x →
  ip b (point (seed s)) < ip b x → ∃ k, ip b (point (seed s)) < ip b (point (dest k))

theorem improve (test : LocalTest) {s v} (h : Orbit s v) (hs : 53 ≤ s.val)
    {x b} (hx : Box rows x) (imp : ip b (point v) < ip b x) :
    ∃ u, Known u ∧ ip b (point v) < ip b (point u) := by
  induction h generalizing x b with
  | root =>
    obtain ⟨k,e⟩ := test s hs x b hx imp
    exact ⟨_,dest_mem k,e⟩
  | @act v h g ih =>
    rw [point_step,← exchange] at imp
    obtain ⟨u,⟨r,hu⟩,t⟩ := ih (b := turn g b) (box_turn g hx) (by rwa [ip_turn])
    refine ⟨_,⟨r,.act hu g⟩,?_⟩
    rwa [point_step,point_step,← exchange,← exchange g b (point u)]

theorem flat {s v} (h : Orbit s v) (hs : s.val < 53) (j : Col)
    (lo : 14 ≤ j.val) (hi : j.val < 15) : v j = 0 := by
  induction h generalizing j with
  | root =>
    have t : ∀ s : Seed, s.val < 53 → ∀ j : Col, 14 ≤ j.val → j.val < 15 → seed s j = 0 := by
      native_decide
    exact t s hs j lo hi
  | act _ g ih =>
    have t : ∀ g (j : Col), 14 ≤ j.val → j.val < 15 →
        14 ≤ (src g j).val ∧ (src g j).val < 15 := by native_decide
    obtain ⟨l,r⟩ := t g j lo hi
    simp [step,ih _ l r]

noncomputable def unit (j : Col) : X := fun k => if k = j then 1 else 0

theorem ip_unit (j) (x : X) : ip (unit j) x = x j := by simp [ip,unit]

theorem ip_aff (b p x : X) (t : ℝ) : ip (b + t • p) x = ip b x + t * ip p x := by
  simp [ip,add_mul,sum_add_distrib,mul_assoc,mul_sum]

/-- Omit the representatives with zero private-private edge.
Tilt a separating functional until it obtains a maximizer outside those
orbits, keeping the strict violation and the same upper bound. -/
theorem domination (test : LocalTest) (b : X) (c : ℝ)
    (h : ∀ v, Known v → ip b (point v) ≤ c) (x : X) (hx : Box rows x) :
    ip b x ≤ c := by
  classical
  by_contra! bad
  let r : ℝ := if 0 ≤ x 14 then 1 else -1
  let p := r • unit 14
  have pe (z) : ip p z = r * z 14 := by
    unfold p
    rw [ip_symm,ip_mul,ip_symm,ip_unit]
  have px : 0 ≤ ip p x := by
    rw [pe]; unfold r; split <;> linarith
  let A := finite_known.toFinset.filter fun v => 0 < ip p (point v)
  have mem (v) : v ∈ A ↔ Known v ∧ 0 < ip p (point v) := by simp [A]
  have h0 : point (seed 53) 14 = 1 := by
    have m : seed 53 14 = 80313433200 := by native_decide
    norm_num [point,liftZ,m]
  have h1 : point (step 10 (seed 53)) 14 = -1 := by
    have m : step 10 (seed 53) 14 = -80313433200 := by native_decide
    norm_num [point,liftZ,m]
  have ne : A.Nonempty := by
    by_cases e : 0 ≤ x 14
    · exact ⟨_,(mem _).mpr ⟨⟨53,.root⟩,by rw [pe,h0]; simp [r,e]⟩⟩
    exact ⟨_,(mem _).mpr ⟨⟨53,.act .root 10⟩,by rw [pe,h1]; simp [r,e]⟩⟩
  let ratio (v) := (c - ip b (point v)) / ip p (point v)
  obtain ⟨v,hv,minv⟩ := exists_min_image A ratio ne
  obtain ⟨km,pos⟩ := (mem v).mp hv
  have tn : 0 ≤ ratio v := div_nonneg (sub_nonneg.mpr (h v km)) pos.le
  have bound (u) (hu : Known u) : ip (b + ratio v • p) (point u) ≤ c := by
    rw [ip_aff]
    by_cases e : 0 < ip p (point u)
    · have l := (le_div_iff₀ e).mp (minv u ((mem u).mpr ⟨hu,e⟩))
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos tn (le_of_not_gt e),h u hu]
  have eq : ip (b + ratio v • p) (point v) = c := by
    rw [ip_aff,show ratio v * _ = c - ip b (point v) from div_mul_cancel₀ _ pos.ne']; ring
  obtain ⟨s,orb⟩ := km
  have hs : 53 ≤ s.val := by
    by_contra! t
    rw [pe] at pos
    simp [point,liftZ,flat orb t 14 (by decide) (by decide)] at pos
  obtain ⟨u,hu,e⟩ := improve test orb hs (b := b + ratio v • p) hx
    (by rw [eq,ip_aff]; linarith [mul_nonneg tn px])
  linarith [bound u hu]

end OpenRecursion.Math.Move
