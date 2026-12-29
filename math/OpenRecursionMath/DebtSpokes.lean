import OpenRecursionMath.DebtPrivate
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- With all separator signs fixed, every private pair can respond
independently. The entire separator polynomial cancels, without any
restriction on the interactions among the separator signs. -/
theorem spokes (l r : I → J) (apart : ∀ i, l i ≠ r i) (p : I → Panel) (H : Draw J → ℝ)
    (box : ∀ (x : Draw I) (y : Draw J), |H y +
      ∑ i, gain (p i) (x i) (y (l i)) (y (r i))| ≤ 1) :
    ∑ i, price (p i) ≤ 1 := by
  let f := fun i (y : Draw J) => take (p i) (y (l i)) (y (r i)) -
    give (p i) (y (l i)) (y (r i))
  have localE (i) : E (f i) = 2 * price (p i) := by
    have avg2 (g : Pair → Pair → ℝ) :
        E (fun y : Draw J => g (y (l i)) (y (r i))) = E (fun s => E (g s)) :=
      two (apart i) (Equiv.refl _) (Equiv.refl _) g
    unfold f
    rw [subE,avg2 (take (p i)),avg2 (give (p i)),payoff]
  have step (y : Draw J) : ∑ i, f i y ≤ 2 := by
    let x := fun i => choose (p i) (y (l i)) (y (r i))
    have u := (abs_le.mp (box x y)).2
    have v := (abs_le.mp (box (fun i => opposite (x i)) y)).1
    simp only [f,take,give,x,sum_sub_distrib] at u v ⊢
    linarith
  have a := leE step
  rw [sumE f] at a
  simp only [localE,← mul_sum] at a
  linarith

theorem spoke_bound (l r : I → J) (apart : ∀ i, l i ≠ r i) (p : I → Panel) (H : Draw J → ℝ)
    (box : ∀ (x : Draw I) (y : Draw J), |H y +
      ∑ i, gain (p i) (x i) (y (l i)) (y (r i))| ≤ 1)
    {M : ℝ} (cap : ∀ i, mass (p i).first ≤ M ∧ mass (p i).second ≤ M) :
    ∑ i, power (p i) ≤ √(2*M) := by
  have t := sum_le_sum (s:=univ) (fun i _ => panel_cost (cap i))
  rw [← mul_sum] at t
  exact t.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (spokes l r apart p H box))

/-- A necessary energy share in the complement of any controlled family. -/
theorem share {V X M : ℝ} (h : X ≤ √(2*M)) (nn : 0 ≤ M) (pos : 0 < V)
    (win : 4*M/V^2 < 16/9) : (1-2*√2/3)*V < V-X := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at win
  have a : 3/2*√M < V := by
    by_contra! bad
    have f := pow_le_pow_left₀ pos.le bad 2
    rw [mul_pow,Real.sq_sqrt nn] at f
    linarith
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith only [h,mul_lt_mul_of_pos_left a (by positivity : (0:ℝ) < √2)]
#print axioms spoke_bound
#print axioms share
end
end OpenRecursion.Math.Debt
