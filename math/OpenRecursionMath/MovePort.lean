import OpenRecursionMath.MoveLocal
namespace OpenRecursion.Math.Move
open Finset
noncomputable section
/-- One terminal. Only the edge to its partner can occur on both pages. -/
structure Port where
  d : ℝ
  u : ℝ
  nn : 0 ≤ u
def port (x : X) (i : Site) : Port := ⟨x (joint i), fan x i, fan_nn _ _⟩
def shift (p : Port) (a : ℝ) : Port := ⟨p.d + a,p.u,p.nn⟩
def join (p q : Port) : Port := ⟨p.d + q.d,p.u+q.u,add_nonneg p.nn q.nn⟩
def sq (p : Port) := p.u + p.d^2
def fee (w : Weight) (p : Port) (t : ℝ) := w.a * √p.u + w.c * |p.d| + price w * |t|
theorem sq_nn (p) : 0 ≤ sq p := add_nonneg p.nn (sq_nonneg _)
theorem shift_zero (p) : shift p 0 = p := by simp [shift]
theorem join_shift (p q : Port) (a : ℝ) : join (shift p a) (shift q (-a)) = join p q := by
  simp [join,shift,add_assoc,add_left_comm]; ring

theorem weights (p : Port) : ∃ w, √(sq p) ≤ fee w p 0 := by
  let s := √(sq p)
  have a : s^2 = sq p := Real.sq_sqrt (sq_nn p)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  let w : Weight := ⟨√p.u/s,|p.d|/s,div_nonneg (Real.sqrt_nonneg _) s0,div_nonneg (abs_nonneg _) s0,by
    rw [div_pow,div_pow,← add_div,Real.sq_sqrt p.nn,sq_abs,← show s^2 = p.u+p.d^2 from a]
    exact div_self_le_one _⟩
  refine ⟨w,?_⟩
  change s ≤ √p.u/s*√p.u+|p.d|/s*|p.d|+price w*|0|
  rw [abs_zero,mul_zero,add_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    ← pow_two,← pow_two,Real.sq_sqrt p.nn,sq_abs,← show s^2 = p.u+p.d^2 from a]
  by_cases e : s = 0
  · simp [e]
  exact le_of_eq (by field_simp;ring)

/-- Both prices use the same coefficient for the shared edge. Their variable
parts cancel exactly when the two spoke energies and that edge exhaust one. -/
theorem settle (p q : Port) (t : ℝ) :
    ∃ w v, √(sq (join p q)) + |t|/20 ≤ fee w p t + fee v q (-t) := by
  let s := √(sq (join p q))
  have e : s^2 = p.u + q.u + (p.d+q.d)^2 := Real.sq_sqrt (sq_nn _)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp := p.nn
  have hq := q.nn
  by_cases z : s = 0
  · let w : Weight := ⟨0,0,le_rfl,le_rfl,by norm_num⟩
    refine ⟨w,w,?_⟩
    change √(sq (join p q)) = 0 at z
    simp [fee,price,w,z]; linarith [abs_nonneg t]
  have pos := lt_of_le_of_ne s0 (Ne.symm z)
  let c := |p.d+q.d|/s
  let a := √p.u/s
  let b := √q.u/s
  have disk : a^2+b^2+c^2 = 1 := by
    unfold a b c
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,Real.sq_sqrt hp,Real.sq_sqrt hq,sq_abs,
      ← e,div_self (pow_ne_zero _ z)]
  have cn : 0 ≤ c := div_nonneg (abs_nonneg _) s0
  let w : Weight := ⟨a, c, by unfold a; positivity,cn,by nlinarith [sq_nonneg b]⟩
  let v : Weight := ⟨b, c, by unfold b; positivity,cn,by nlinarith [sq_nonneg a]⟩
  have h : a*√p.u+b*√q.u+c*|p.d+q.d| = s := by
    unfold a b c
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,
      ← pow_two,← pow_two,← pow_two,Real.sq_sqrt hp,Real.sq_sqrt hq,sq_abs,← e]
    field_simp; ring
  have taxEq : price w + price v = 1/20 := by unfold price; dsimp only [w,v]; linarith
  refine ⟨w,v,?_⟩
  rw [fee,fee,abs_neg]
  change s + _ ≤ a * _ + c * _ + _ + (b * _ + c * _ + _)
  linarith only [h,mul_le_mul_of_nonneg_left (abs_add_le p.d q.d) cn,congrArg (fun z => z * |t|) taxEq]
end
end OpenRecursion.Math.Move
