import OpenRecursionMath.DebtSampling
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

open Walsh
abbrev Vec := Row → ℝ
def dist (d : Vec) := max (|d 0|+|d 3|) (|d 1|+|d 2|)
def link (d : Vec) (s t : Pair) :=
  d 0*sign s.1*sign t.1 + d 1*sign s.1*sign t.2 +
  d 2*sign s.2*sign t.1 + d 3*sign s.2*sign t.2

def toggle (b : Bool) : Bool ≃ Bool :=
  Function.Involutive.toPerm (fun x => x ^^ b) (by intro x; cases b <;> cases x <;> rfl)
def action (swap u v : Bool) : Pair ≃ Pair :=
  (if swap then Equiv.prodComm _ _ else Equiv.refl _).trans
    (Equiv.prodCongr (toggle u) (toggle v))
def adapt (z : ℝ) : Bool := decide (z < 0)

theorem adapted (z) : z * sign (adapt z) = |z| := by
  by_cases h : z < 0
  · simp [adapt,h,sign,abs_of_neg h]
  simp [adapt,h,sign,abs_of_nonneg (le_of_not_gt h)]

theorem pay_link (d : Vec) (swap u v : Bool) :
    E (fun s => link d s (action swap u v s)) =
      if swap then d 2*sign u+d 1*sign v else d 0*sign u+d 3*sign v := by
  cases swap <;> cases u <;> cases v <;>
    norm_num [link,E,Pair,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,
      action,toggle,Function.Involutive.toPerm,sign] <;> ring

theorem signed_law (d : Vec) :
    ∃ p q : Pair ≃ Pair, (∀ s, q s = (!(p s).1,!(p s).2)) ∧
    E (fun s => link d s (p s)) = dist d ∧ E (fun s => link d s (q s)) = -dist d := by
  have rev (b u v) (s : Pair) : action b (!u) (!v) s =
      (!(action b u v s).1,!(action b u v s).2) := by
    rcases s with ⟨i,j⟩
    cases i <;> cases j <;> cases b <;> cases u <;> cases v <;> rfl
  have neg (b) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  unfold dist
  rcases le_total (|d 0|+|d 3|) (|d 1|+|d 2|) with m|m
  · rw [max_eq_right m]
    refine ⟨_,_,rev true (adapt (d 2)) (adapt (d 1)),?_⟩
    simp [pay_link,neg,adapted,add_comm]
  rw [max_eq_left m]
  refine ⟨_,_,rev false (adapt (d 0)) (adapt (d 3)),?_⟩
  simp [pay_link,neg,adapted,add_comm]

def Cap (d : Vec) (M : ℝ) :=
  d 0^2+d 1^2 ≤ M ∧ d 0^2+d 2^2 ≤ M ∧ d 3^2+d 1^2 ≤ M ∧ d 3^2+d 2^2 ≤ M

theorem link_cost {d M} (h : Cap d M) :
    mass d ≤ √(2*M) * dist d := by
  let a := max |d 0| |d 3|
  let b := max |d 1| |d 2|
  have ha : 0 ≤ a := (abs_nonneg _).trans (le_max_left _ _)
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have bound : a^2+b^2 ≤ M := by
    unfold a b
    rcases max_choice |d 0| |d 3| with i|i <;> rcases max_choice |d 1| |d 2| with j|j <;>
      rw [i,j,sq_abs,sq_abs] <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  have r : a+b ≤ √(2*M) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a-b)])
  have cost (x y : ℝ) : x^2+y^2 ≤ max |x| |y| * (|x|+|y|) := by
    rw [mul_add,← sq_abs,← sq_abs y,pow_two,pow_two]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have left := (cost (d 0) (d 3)).trans (mul_le_mul_of_nonneg_left (le_max_left _ (|d 1|+|d 2|)) ha)
  have right := (cost (d 1) (d 2)).trans (mul_le_mul_of_nonneg_left (le_max_right (|d 0|+|d 3|) _) hb)
  have nn : 0 ≤ dist d := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_left _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right r nn)
  rw [mass,show (univ : Finset Row) = {0,1,2,3} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton]
  unfold dist a b;linarith
end
end OpenRecursion.Math.Debt
