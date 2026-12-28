import OpenRecursionMath.SixTriangle
namespace OpenRecursion.Math.Six
open Finset Walsh
noncomputable section

/-- Add a free offset while shrinking the triangle to stay inside the box. -/
def drift (a : ℝ) : X := a • point (seed 11) + (1-a) • point (seed 0)

theorem offset (a : ℝ) : drift a 15 = 1-a := by
  have c : seed 0 15 = 840 := by native_decide
  have t := (tri (Orbit.root (s := 11))).2.1
  simp only [drift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t]
  norm_num [point,liftZ,c]

theorem drift_mass (a : ℝ) (i : Site) : mass (drift a) i = a^2 * (1/4) := by
  have c : ∀ i j, inc i j = true → seed 0 j = 0 := by native_decide
  rw [← (tri (Orbit.root (s := 11))).2.2 i]
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split
  · rename_i h
    simp [drift,point,liftZ,c i j h,mul_pow]
  · simp

theorem sharp_rate {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    Bounded (drift a) ∧ L (drift a) = 3*a ∧ score (drift a) = 16/(9*a^2) ∧
      ∀ y, Tight y → 1-a ≤ len (drift a - y) := by
  have box : Box rows (drift a) := by
    intro r hr
    rw [drift,ip_add,ip_mul,ip_mul]
    have aux (s : Seed) := box_mem (Orbit.root (s := s)) r hr
    linarith [mul_le_mul_of_nonneg_left (aux 11) ha.le,
      mul_le_mul_of_nonneg_left (aux 0) (sub_nonneg.mpr hb)]
  have root : √(a^2 * (1/4)) = a/2 := by
    rw [show a^2 * (1/4) = (a/2)^2 by ring,Real.sqrt_sq (by positivity)]
  have top : peak (drift a) = a^2 * (1/4) :=
    sup'_eq_of_forall _ _ (fun i _ => (true_mass _ i).trans (drift_mass a i))
  have v : variance (value (drift a)) = 3*a^2/4 := by
    rw [true_variance]
    have e := total (drift a)
    norm_num [drift_mass,Site] at e
    linarith
  refine ⟨(bounded_iff _).mpr box,?_,?_,?_⟩
  · norm_num [L,drift_mass,root,Site]; ring
  · rw [score,top,v]; field_simp; ring
  · rintro _ ⟨z,hz,rfl⟩
    let u := drift a - point z
    have e : u 15 = 1-a := by simp [u,offset,(tri hz).2.1]
    have d : u 15 * u 15 ≤ ip u u := single_le_sum
      (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (mem_univ 15)
    rw [e,← len_sq] at d
    change 1-a ≤ len u
    nlinarith [len_nn u]

end
end OpenRecursion.Math.Six
