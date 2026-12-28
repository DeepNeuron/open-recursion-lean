import OpenRecursionMath.MoveFee

namespace OpenRecursion.Math.Move
open Finset
noncomputable section
structure Weight where
  a : ℝ
  c : ℝ
  ha : 0 ≤ a
  hc : 0 ≤ c
  disk : a^2+c^2 ≤ 1
def price (w : Weight) := (1-2*w.a^2-w.c^2)/2 + 1/40
def filterRow (i : Site) (j : Col) := inc i j && j != joint i
def fan (x : X) (i : Site) := ∑ j, if filterRow i j then x j ^ 2 else 0
def mass (x : X) (i : Site) := ∑ j, if inc i j then x j ^ 2 else 0
def term (w : Weight) (x : X) (i : Site) := w.a * √(fan x i) + w.c * |x (joint i)|
def tilt (x : X) (i : Site) : ℝ :=
  if i.val < 2 then |x 16| else if i.val < 4 then |x 17| else 0
def bill (w : Site → Weight) (x : X) := ∑ i, (term (w i) x i + price (w i) * tilt x i)

theorem fan_nn (x i) : 0 ≤ fan x i := sum_nonneg fun j _ => by split <;> positivity
theorem total (x i) : mass x i = fan x i + x (joint i)^2 := by
  have e : ∀ i, inc i (joint i) = true := by native_decide
  rw [show x (joint i)^2 = ∑ j, if j = joint i then x j ^ 2 else 0 by simp,
    mass,fan,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  by_cases h : j = joint i
  · simp [h,e,filterRow]
  simp [filterRow,h]

theorem weak (w x i) : term w x i ≤ √(mass x i) := by
  rw [term,total]
  have n := fan_nn x i
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (w.a*|x (joint i)|-w.c*√(fan x i)),
    mul_le_mul_of_nonneg_right w.disk (show 0 ≤ fan x i + x (joint i)^2 by positivity),
    congrArg (fun r => w.c^2 * r) (Real.sq_sqrt n),
    congrArg (fun r => w.a^2 * r) (Real.sq_sqrt n),
    congrArg (fun r => w.c^2 * r) (sq_abs (x (joint i))),
    congrArg (fun r => w.a^2 * r) (sq_abs (x (joint i)))]

theorem young (m a f : ℝ) (hm : 0 < m) : 2*a*f ≤ m*a^2+f^2/m := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hm]
  nlinarith only [sq_nonneg (m*a-f)]

theorem cost (w : Weight) (u d t m k : ℝ) (hu : 0 ≤ u) (hm : 0 < m) (ht : 0 ≤ t)
    (h : (u+d^2)*(m+t)+d^2*t ≤ (k-m-t)*((m+t)*(m+2*t))) :
    2*(w.a*√u+w.c*|d| + price w*t) ≤ k + t/20 := by
  have p : u/(m+2*t)+d^2/(m+t) ≤ k-m-t := by
    rw [div_add_div _ _ (by positivity : m+2*t ≠ 0) (by positivity : m+t ≠ 0),
      div_le_iff₀ (by positivity)]
    nlinarith only [h]
  have a := young (m+2*t) w.a (√u) (by positivity)
  have b := young (m+t) w.c |d| (by positivity)
  rw [Real.sq_sqrt hu] at a
  rw [sq_abs] at b
  unfold price
  linarith only [p,a,b,mul_le_mul_of_nonneg_left w.disk hm.le]

theorem load_cast (v i) : (load v i : ℝ) = mass (liftZ v) i := by
  simp [load,mass,liftZ,Int.cast_sum]
theorem tax_cast (v i) : (tax v i : ℝ) = tilt (liftZ v) i := by simp [tax,tilt,liftZ]
theorem bill_ok (w) {v r} (h : OK v r) : bill w (liftZ v) ≤ 3 * (r : ℝ) := by
  have aux (i) : 40 * (term (w i) (liftZ v) i + price (w i) * tilt (liftZ v) i)
      ≤ 20 * (charge v i : ℝ) + (tax v i : ℝ) := by
    let m := mult (load v i) (tax v i)
    obtain ⟨p,n,d⟩ := h.1 i
    have z : (load v i : ℝ) * ((m : ℝ)+tax v i) + (v (joint i) : ℝ)^2 * tax v i ≤
        ((charge v i : ℝ)-m-tax v i)*(((m : ℝ)+tax v i)*(m+2*(tax v i : ℝ))) := by exact_mod_cast d
    rw [load_cast,total] at z
    have e := cost (w i) _ (liftZ v (joint i)) _ (m : ℝ) (charge v i : ℝ) (fan_nn (liftZ v) i)
      (by exact_mod_cast p) (show 0 ≤ (tax v i : ℝ) by exact_mod_cast n) z
    rw [term,← tax_cast]; linarith only [e]
  have a := sum_le_sum (s := univ) fun i _ => aux i
  rw [← mul_sum] at a
  have l : (∑ i, (20*(charge v i : ℝ)+(tax v i : ℝ))) ≤ 120*(r : ℝ) := by
    exact_mod_cast (show invoice v ≤ 120*r from h.2)
  unfold bill; linarith

end
end OpenRecursion.Math.Move
