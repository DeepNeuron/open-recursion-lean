import OpenRecursionMath.GlueDual
import OpenRecursionMath.SixPaper

namespace OpenRecursion.Math.Glue
open Finset
noncomputable section
def localL (z : X) := P z + ∑ k, √(z 0 ^ 2 + spoke z k)
def Budget (r : ℝ) (z : X) := ∀ a ∈ rows, ip (liftZ a) z ≤ r

theorem square_nn (z f) : 0 ≤ square z f := by apply sum_nonneg; intro i _; split <;> positivity
theorem scale_sq (a : ℝ) (z f) : square (a • z) f = a^2 * square z f := by
  simp only [square,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl; intro j _
  split <;> simp [mul_pow]
theorem scale_P {a : ℝ} (ha : 0 ≤ a) (z) : P (a • z) = a * P z := by
  simp only [P,scale_sq,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha,mul_sum]
theorem scale_L {a : ℝ} (ha : 0 ≤ a) (z) : localL (a • z) = a * localL z := by
  rw [localL,scale_P ha,localL,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl; intro j _
  simp only [spoke,scale_sq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

def incl : Six.Col ↪ Col := ⟨fun i => i.castSucc,fun _ _ e => Fin.ext (congrArg (fun k : Col => k.val) e)⟩
def forget (z : X) : Six.X := fun j => z (incl j)

theorem sum_col (f : Col → ℝ) : (∑ j, f j) = f 16 + ∑ j, f (incl j) := by
  have e : (univ : Finset Col) = insert 16 (univ.map incl) := by native_decide
  rw [e,sum_insert (by native_decide : (16:Col) ∉ univ.map incl),sum_map]

theorem row_spec (t : Site → Bool) (a : Bool) (z : X) :
    ip (liftZ (row t a)) z =
      -(sector t : ℝ) * z 16 + Walsh.sign a * Six.value (forget z) t := by
  have e : ∀ t a j, row t a (incl j) = Six.row t a j := by native_decide
  have k : row t a 16 = -sector t := by simp [row]
  rw [← Six.eval_row,ip,sum_col]
  simp only [liftZ,k,e,Int.cast_neg,Six.ip,Six.liftZ,forget]

theorem local_mass (z : X) (i : Site) :
    square z (inc i) = Six.mass (forget z) i := by
  have e : ∀ i j, inc i (incl j) = Six.inc i j := by native_decide
  have h : ∀ i, inc i 16 = false := by native_decide
  rw [square,sum_col]
  simp [e,h,Six.mass,forget]

theorem terminal_mass (z : X) (k : Port) :
    square z (inc (terminal k)) = z 0 ^ 2 + spoke z k := by
  have e : ∀ k, inc (terminal k) 0 = true := by native_decide
  rw [show z 0 ^ 2 = ∑ j : Col, if j = 0 then z j ^ 2 else 0 by simp,
    spoke,square,square,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  by_cases h : j = 0
  · simp [h,e,fan]
  simp [fan,h]

theorem sum_site (f : Site → ℝ) :
    (∑ i, f i) = (∑ j, f (site j)) + ∑ k, f (terminal k) := by
  let e : (Leaf ⊕ Port) ≃ Site :=
    ⟨Sum.elim site terminal,fun i => if h : i.val < 2 then .inr ⟨_,h⟩ else .inl ⟨i.val-2,by omega⟩,
      by intro j; cases j with
         | inl i => fin_cases i <;> rfl
         | inr i => fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  rfl

theorem balanced {z : X} (hz : Budget 1 z) (e : z 16 = 0) : localL z ≤ 3 := by
  have b : Six.Box Six.rows (forget z) := by
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    have t := hz _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    rw [row_spec,e,mul_zero,zero_add] at t
    rwa [Six.eval_row]
  have t := Six.root_bound Six.support b
  rw [Six.L,sum_site] at t
  simp_rw [← local_mass,terminal_mass] at t
  exact t

theorem balanced_scaled {z : X} {r : ℝ} (hr : 0 < r) (hz : Budget r z)
    (e : z 16 = 0) : localL z ≤ 3 * r := by
  have b : Budget 1 (r⁻¹ • z) := by
    intro a ha
    rw [ip_mul,← div_eq_inv_mul,div_le_iff₀ hr,one_mul]
    exact hz a ha
  have h := balanced b (by simp [e])
  rwa [scale_L (inv_nonneg.mpr hr.le),← div_eq_inv_mul,div_le_iff₀ hr] at h

end
end OpenRecursion.Math.Glue
