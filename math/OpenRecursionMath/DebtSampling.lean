import OpenRecursionMath.Interference
import OpenRecursionMath.LoopBound
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

abbrev Pair := Bool × Bool
def E {α : Type} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α

section
variable {α : Type} [Fintype α]
theorem addE (f g : α → ℝ) :
    E (fun x => f x + g x) = E f + E g := by simp [E,sum_add_distrib,add_div]
theorem subE (f g : α → ℝ) :
    E (fun x => f x - g x) = E f - E g := by simp [E,sum_sub_distrib,sub_div]
theorem sumE {ι : Type} [Fintype ι] (f : ι → α → ℝ) :
    E (fun x => ∑ i, f i x) = ∑ i, E (f i) := by
  simp only [E,div_eq_mul_inv,← sum_mul];rw [sum_comm]
theorem constE [Nonempty α] (r : ℝ) : E (fun _ : α => r) = r := by
  have n : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [E,nsmul_eq_mul,mul_div_cancel_left₀ _ n]
theorem leE [Nonempty α] {f : α → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) : E f ≤ r := by
  rw [← constE (α:=α) r]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
theorem permE (p : α ≃ α) (f : α → ℝ) : E (fun x => f (p x)) = E f := by
  rw [E,E,Equiv.sum_comp]
end

variable {J : Type} [DecidableEq J] [Fintype J]
abbrev Draw (J : Type) := J → Pair

def swapAt (i : J) (z : Draw J × Pair) : Draw J × Pair :=
  (Function.update z.1 i z.2, z.1 i)

theorem resample (i : J) (f : Draw J → ℝ) :
    E f = E (fun y => E (fun s => f (Function.update y i s))) := by
  have inv : Function.Involutive (swapAt i) := by
    rintro ⟨y,s⟩
    simp [swapAt]
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ inv) (fun z => f z.1)
  change (∑ z : Draw J × Pair, f (Function.update z.1 i z.2)) =
    ∑ z : Draw J × Pair, f z.1 at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simp only [E,div_eq_mul_inv,← sum_mul,h]
  norm_num [Pair,Fintype.card_prod];ring

theorem single (i : J) (f : Pair → ℝ) : E (fun y : Draw J => f (y i)) = E f := by
  rw [resample i];simp only [Function.update_self,constE]

theorem two {i j : J} (h : i ≠ j) (p q : Pair ≃ Pair) (f : Pair → Pair → ℝ) :
    E (fun y : Draw J => f (p (y i)) (q (y j))) = E (fun a => E (f a)) := by
  rw [resample j]
  simp only [Function.update_self,Function.update_of_ne h,permE]
  rw [single i (fun z => E (f (p z))),permE p (fun z => E (f z))]

/-- Tie the second endpoint to a signed permutation of the first. -/
def tie (a b : J) (p : Pair ≃ Pair) (y : Draw J) (i : J) := if i = b then p (y a) else y i

def Apart (a b i j : J) := i ≠ j ∧ (i = b → j ≠ a) ∧ (j = b → i ≠ a)

theorem local_law {a b i j : J} (h : Apart a b i j) (p : Pair ≃ Pair) (f : Pair → Pair → ℝ) :
    E (fun y : Draw J => f (tie a b p y i) (tie a b p y j)) = E (fun s => E (f s)) := by
  by_cases e : i=b
  · simp only [tie,if_pos e,if_neg (show j ≠ b by rw [← e];exact h.1.symm)]
    exact two (h.2.1 e).symm p (Equiv.refl _) f
  by_cases d : j=b
  · simp only [tie,if_neg e,if_pos d]
    exact two (h.2.2 d) (Equiv.refl _) p f
  simp only [tie,if_neg e,if_neg d]
  exact two h.1 (Equiv.refl _) (Equiv.refl _) f
end
end OpenRecursion.Math.Debt
