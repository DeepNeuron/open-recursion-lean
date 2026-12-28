import OpenRecursionMath.GlueProfiles
namespace OpenRecursion.Math.Glue
open Finset
noncomputable section

theorem gate : P (liftZ (seed 0)) = (S:ℝ) * √2 ∧ loadZ 0 = 2 * S^2 ∧
    direct 0 = 0 ∧ tilt 0 = S := by
  have h : ∀ i, squareZ (seed 0) (inc (site i)) = if i = 0 then 2 * S^2 else 0 := by native_decide
  refine ⟨?_,by native_decide⟩
  unfold P
  have m (i : Leaf) : √(square (liftZ (seed 0)) (inc (site i))) =
      if i = 0 then (S:ℝ) * √2 else 0 := by
    rw [square_cast,h]
    split
    · push_cast
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num [S])]
      ring
    simp
  simp_rw [m]
  simp

theorem pair_bound {x y} (hx : Known x) (hy : Known y)
    {q p : ℝ} (hp : p = A (liftZ x)) (hq : q = A (liftZ y))
    (p0 : 0 < p) (q0 : 0 < q) :
    q * P (liftZ x) + p * P (liftZ y) + √(mix (liftZ x) (liftZ y) q p)
      ≤ (q+p) * S * (2*√2) := by
  obtain ⟨s,ox⟩ := hx
  obtain ⟨t,oy⟩ := hy
  obtain ⟨px,ux,ax,dx⟩ := invariant ox
  obtain ⟨py,uy,ay,dy⟩ := invariant oy
  rw [ax] at hp
  rw [ay] at hq
  rw [px,py,mix,ux,uy,dx,dy]
  subst p q
  by_cases e : s = 0 ∧ t = 0
  · obtain ⟨rfl,rfl⟩ := e
    rw [gate.1, gate.2.1,gate.2.2.1,gate.2.2.2]
    push_cast
    have h : √(2 * ((S:ℝ)^2 * (2*S^2) + S^2 * (2*S^2)) +
        4 * (S*0 + S*0)^2) = 2*(S:ℝ)^2*√2 := by
      rw [show (2 * ((S:ℝ)^2 * (2*S^2) + S^2 * (2*S^2)) +
        4 * (S*0 + S*0)^2) = (2*(S:ℝ)^2)^2 * 2 by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    push_cast at h
    rw [h]; exact le_of_eq (by ring)
  obtain ⟨a,b⟩ := pairs s t (by exact_mod_cast p0) (by exact_mod_cast q0) e
  have r : √((penalty s t : ℝ)) ≤ (margin s t : ℝ)/4 := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact div_nonneg (by exact_mod_cast a) (by norm_num)
    have m : 16 * (penalty s t : ℝ) ≤ (margin s t : ℝ)^2 := by exact_mod_cast b
    linarith
  unfold penalty margin at r
  push_cast at r
  have l : (11:ℝ)/4 ≤ 2 * √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left l (mul_nonneg (add_nonneg q0.le p0.le) (by norm_num [S] : (0:ℝ) ≤ S)))
  linarith only [r,mul_le_mul_of_nonneg_left (root_cost s) q0.le,
    mul_le_mul_of_nonneg_left (root_cost t) p0.le]

theorem tilt_le {v} (h : Known v) : A (liftZ v) ≤ (S:ℝ) := by
  obtain ⟨s,o⟩ := h
  rw [(invariant o).2.2.1]
  exact_mod_cast (data s).2.2.2

end
end OpenRecursion.Math.Glue
