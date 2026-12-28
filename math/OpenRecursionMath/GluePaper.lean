import OpenRecursionMath.GlueCube

/-! Paper I.1. One shared pair, arbitrarily many disjoint pages of at most
four private signs. Positions 0 and 15 sum across pages. Slot 16 is
auxiliary and is ignored in the polynomial. -/
namespace OpenRecursion.Math.Glue
open Finset Walsh
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

theorem true_influence (x : I → X) (r : Node I) :
    influence (output x) r = ∑ e, if r ∈ masks e then coeff x e ^ 2 else 0 := by
  have t : influence (output x) r = influence (signal x) r := by
    simp only [influence,output,add_sub_add_right_eq_sub]
  rw [t,signal,influence_synth _ masks_inj]

theorem true_variance (x : I → X) : variance (output x) = ∑ e, coeff x e ^ 2 := by
  have zero : mean (signal x) = 0 := mean_synth _ (fun j =>
    card_pos.mp (by rw [mask_size]; decide))
  let c := ∑ i, x i 15
  have mc (a : ℝ) : mean (fun _ : Cube (Node I) => a) = a := by
    have hn : (Fintype.card (Cube (Node I)) : ℝ) ≠ 0 := by positivity
    simp only [mean,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have add (a : ℝ) (f : Cube (Node I) → ℝ) : mean (fun t => f t + a) = mean f + a := by
    have h := mc a
    unfold mean at h ⊢
    simp only [mul_add,sum_add_distrib,h]
  have mul : mean (fun t => 2*c * signal x t) = 0 := by
    rw [← mul_zero (2*c),← zero]
    unfold mean
    rw [mul_sum univ _ (2*c)]
    apply sum_congr rfl; intro t _; ring
  have sq (t) : output x t ^ 2 = (signal x t ^ 2 + 2*c * signal x t) + c^2 := by
    change (signal x t + c)^2 = _; ring
  have z : mean (output x) = c := (add c (signal x)).trans (by rw [zero,zero_add])
  have sm (f g : Cube (Node I) → ℝ) : mean (fun t => f t + g t) = mean f + mean g := by
    simp [mean,mul_add,sum_add_distrib]
  rw [variance,z]
  simp_rw [sq]
  rw [add,sm (fun t => signal x t ^ 2) (fun t => 2*c * signal x t),mul,add_zero,add_sub_cancel_right]
  exact energy _ masks_inj

theorem total (x : I → X) :
    ∑ r, influence (output x) r = 2 * variance (output x) := by
  simp_rw [true_influence]
  rw [sum_comm,true_variance,mul_sum]
  apply sum_congr rfl; intro e _
  rw [sum_ite_mem,univ_inter,sum_const,mask_size]
  simp

theorem restricted (z : X) (f : Col → Bool) (h : f 0 = false ∧ f 15 = false ∧ f 16 = false) :
    square z f = ∑ j, if f (incl (slot j)) then z (incl (slot j))^2 else 0 := by
  rw [square,sum_col,sum_six]
  simp only [show incl 0 = 0 by rfl,show incl 15 = 15 by rfl,h.1,h.2.1,h.2.2]
  simp

theorem leaf_load (x : I → X) (i : I) (r : Leaf) :
    influence (output x) (.inr (i,r)) = square (x i) (inc (site r)) := by
  have m : ∀ r j, site r ∈ Six.edges (slot j) ↔ inc (site r) (incl (slot j)) = true := by native_decide
  have h : ∀ r, inc (site r) 0 = false ∧ inc (site r) 15 = false ∧ inc (site r) 16 = false := by
    native_decide
  rw [true_influence,Fintype.sum_option,Fintype.sum_prod_type,restricted _ _ (h r)]
  rw [if_neg (by simp [masks] : Sum.inr (i,r) ∉ masks none),zero_add,sum_eq_single i]
  · simp only [mem_pr,m,true_and,coeff]
  · intro j _ ne; simp [mem_pr,Ne.symm ne]
  simp

theorem port_load (x : I → X) (k : Port) :
    influence (output x) (.inl k) = common x k := by
  have m : ∀ k j, terminal k ∈ Six.edges (slot j) ↔ fan k (incl (slot j)) = true := by native_decide
  have h : ∀ k, fan k 0 = false ∧ fan k 15 = false ∧ fan k 16 = false := by native_decide
  have p : Sum.inl k ∈ masks (I := I) none := by fin_cases k <;> simp [masks]
  rw [true_influence,Fintype.sum_option,Fintype.sum_prod_type,if_pos p]
  simp only [common,spoke,restricted _ _ (h k),mem_term,m,coeff]

theorem roots (x : I → X) : (∑ r, √(influence (output x) r)) = L x := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
  simp only [port_load,leaf_load,L,P]

def peak (x : I → X) := univ.sup' ⟨(Sum.inl 0 : Node I),mem_univ _⟩ (influence (output x))
def score (x : I → X) := 4 * peak x / variance (output x)^2

variable [Nonempty I]

theorem frustration {x : I → X} (h : ∀ t, |output x t| ≤ 1) :
    (∑ r, √(influence (output x) r)) + (3 - 2*√2) * excess x ≤ 3 := by
  rw [roots]; exact deficit ((physical x).mp h)

omit [Nonempty I] in
theorem floor_aux {x : I → X} (hv : 0 < variance (output x)) :
    16 ≤ score x * L x ^ 2 := by
  have nn (r) : 0 ≤ influence (output x) r := by
    rw [true_influence]; apply sum_nonneg; intro _ _; split <;> positivity
  have top (r) : influence (output x) r ≤ peak x := le_sup' _ (mem_univ r)
  have hp := (nn (Sum.inl 0)).trans (top _)
  have a : 2 * variance (output x) ≤ √(peak x) * L x := by
    rw [← total,← roots,mul_sum]
    apply sum_le_sum
    intro r _
    have e := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (top r))
      (Real.sqrt_nonneg (influence (output x) r))
    rwa [← sq,Real.sq_sqrt (nn r)] at e
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hp] at b
  rw [score,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem no_escape {x : I → X} (h : ∀ t, |output x t| ≤ 1) (hv : 0 < variance (output x)) :
    16/9 ≤ score x ∧ (0 < excess x → 16/9 < score x) := by
  have l := bound ((physical x).mp h)
  have nn : 0 ≤ L x := by rw [← roots]; exact sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have a := floor_aux hv
  have c : 0 < score x := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg bad (sq_nonneg (L x))]
  constructor
  · have d : L x ^ 2 ≤ 9 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left d c.le]
  intro e
  have g : 0 < gap := by unfold gap; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have m := deficit ((physical x).mp h)
  have q : L x < 3 := by linarith [mul_pos g e]
  have d : L x ^ 2 < 9 := by nlinarith
  linarith [mul_lt_mul_of_pos_left d c]

#print axioms frustration
#print axioms no_escape
end
end OpenRecursion.Math.Glue
