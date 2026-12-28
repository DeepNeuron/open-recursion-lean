import OpenRecursionMath.GlueSectors
namespace OpenRecursion.Math.Glue
open Finset
noncomputable section
variable {I : Type} [Fintype I]

theorem adjusted (x : I → X) (u v a b : I → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    L (fun i => adjust (x i) (u i) (v i) (a i) (b i)) = L x := by
  let z (i) := adjust (x i) (u i) (v i) (a i) (b i)
  have same (i) (f : Col → Bool) (e : f 0 = false ∧ f 15 = false ∧ f 16 = false) :
      square (z i) f = square (x i) f := by
    apply sum_congr rfl; intro j _
    by_cases h0 : j = 0
    · simp [h0,e]
    by_cases h1 : j = 15
    · simp [h1,e]
    by_cases h2 : j = 16
    · simp [h2,e]
    simp [z,adjust,h0,h1,h2]
  have p : ∀ k, inc (site k) 0 = false ∧ inc (site k) 15 = false ∧ inc (site k) 16 = false := by
    native_decide
  have w : ∀ k, fan k 0 = false ∧ fan k 15 = false ∧ fan k 16 = false := by native_decide
  have sc : ∑ i, z i 0 = ∑ i, x i 0 := by
    simp [z,adjust,sum_sub_distrib,div_eq_mul_inv,← sum_mul,ha,hb]
  change L z = _
  simp only [L,P,common,spoke,same _ _ (p _),same _ _ (w _),sc]

def excess (x : I → X) := max 0 ((∑ i, max (radius (x i) false) (radius (x i) true)) - 1)

variable [Nonempty I]
theorem deficit {x : I → X} (h : Bounded x) : L x + gap * excess x ≤ 3 := by
  obtain ⟨u,a,su,sa,hu⟩ := allocate h false
  obtain ⟨v,b,sv,sb,hv⟩ := allocate h true
  let z (i) := adjust (x i) (u i) (v i) (a i) (b i)
  let r (i) := (u i + v i)/2
  have t (i) : z i 16 = (u i-v i)/2 := by simp [z,adjust]
  have sr : ∑ i, r i = 1 := by simp only [r,div_eq_mul_inv,← sum_mul,sum_add_distrib,su,sv]; norm_num
  have sz : (∑ i, z i 16) = 0 := by
    simp only [t,div_eq_mul_inv,← sum_mul,sum_sub_distrib,su,sv]; norm_num
  have hz (i) : Budget (r i) (z i) := adjust_box (hu i).2.2 (hv i).2.2
  have rr (i) : 0 ≤ r i := div_nonneg (add_nonneg (hu i).1 (hv i).1) (by norm_num)
  have e := balance z r rr hz sz
  have l : L z = L x := adjusted _ _ _ _ _ sa sb
  rw [l,sr,mul_one] at e
  have ex : excess x ≤ ∑ i, |z i 16| := by
    apply max_le (sum_nonneg fun _ _ => abs_nonneg _)
    rw [sub_le_iff_le_add,← sr,← sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [t]
    have aux (m n : ℝ) : max m n ≤ |(m-n)/2| + (m+n)/2 := by
      rw [max_le_iff]; constructor <;> linarith only [le_abs_self ((m-n)/2),neg_le_abs ((m-n)/2)]
    exact (max_le_max (hu i).2.1 (hv i).2.1).trans (aux _ _)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ex gap_nn)) e

theorem bound {x : I → X} (h : Bounded x) : L x ≤ 3 :=
  (le_add_of_nonneg_right (mul_nonneg gap_nn (le_max_left 0 _))).trans (deficit h)

end
end OpenRecursion.Math.Glue
