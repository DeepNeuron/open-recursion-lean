import OpenRecursionMath.LoopPrice
import OpenRecursionMath.DebtReserve
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section
open scoped Classical

def flag (w : Weight) : ℝ := if Low w then 1 else 0
theorem mark (w) : flag w = 0 ∨ flag w = 1 := by unfold flag; split <;> simp
def pay (w : Weight) (p : Port) (t : ℝ) := w.a * √p.u + w.c * |p.d| + rate w * |t|
theorem pay_zero (w p) : pay w p 0 = fee w p 0 := by simp [pay,fee]


theorem marked_price {w : Site → Weight} (hw : Debt.Marked w)
    {x r} (hr : 0 ≤ r) (hx : Budget r x) : net w x ≤ 102/35*r := by
  have a : Tariff w (35/34) := by
    have ch : Cheap w := by
      rcases hw with h|h
      · exact ⟨0,h⟩
      exact ⟨2,h⟩
    refine ⟨ch,by norm_num,le_rfl,?_,?_⟩
    · intro v hv
      exact (Debt.improved hw (by norm_num [S]) (all_ok hv) (Debt.pass hv)).imp_right
        (fun h => by linarith)
    intro f v hv
    exact (Debt.improved_face hw f hv).imp_right (fun h => by linarith)
  linarith [scaled_price a hr hx]

theorem loose280 (w : Site → Weight) {x r} (hr : 0 ≤ r) (hx : Budget r x) :
    net w x + (3/70)*(flag (w 0) + flag (w 2))*r ≤ 3*r := by
  by_cases e : Debt.Marked w
  · have a := marked_price e hr hx
    rcases mark (w 0) with h|h <;> rcases mark (w 2) with k|k <;> rw [h,k] <;> linarith
  have g : ¬ Low (w 0) := fun m => e (.inl m)
  have j : ¬ Low (w 2) := fun m => e (.inr m)
  simp only [flag,if_neg g,if_neg j,add_zero,mul_zero,zero_mul]
  apply le_trans _ (local_price w hr hx)
  apply Finset.sum_le_sum
  intro i _
  have n : 0 ≤ tilt x i := by unfold tilt; split; exact abs_nonneg _; split <;> simp
  unfold rate;linarith


theorem loose (w : Site → Weight) {x r} (hr : 0 ≤ r) (hx : Budget r x) :
    net w x + (3/100)*(flag (w 0) + flag (w 2))*r ≤ 3*r := by
  have k := loose280 w hr hx
  rcases mark (w 0) with a|a <;> rcases mark (w 2) with b|b <;> rw [a,b] at k ⊢ <;> linarith

theorem match_fee (p q : Port) (t : ℝ) :
    ∃ w v, √(sq (join p q)) ≤ pay w p t + pay v q (-t) ∧ 1 ≤ flag w + flag v := by
  let s := √(sq (join p q))
  have e : s^2 = p.u + q.u + (p.d+q.d)^2 := Real.sq_sqrt (sq_nn _)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp := p.nn
  have hq := q.nn
  by_cases z : s = 0
  · let w : Weight := ⟨0,0,le_rfl,le_rfl,by norm_num⟩
    refine ⟨w,w,?_⟩
    change √(sq (join p q)) = 0 at z
    have h : Low w := by norm_num [Low,w]
    constructor
    · simp [pay,rate,price,w,z]
    simp only [flag,if_pos h];norm_num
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
  have taxEq : rate w + rate v = 0 := by unfold rate price; dsimp only [w,v]; linarith
  refine ⟨w,v,?_,?_⟩
  · rw [pay,pay,abs_neg]
    change s ≤ a * _ + c * _ + _ + (b * _ + c * _ + _)
    linarith only [h,mul_le_mul_of_nonneg_left (abs_add_le p.d q.d) cn,congrArg (fun z => z * |t|) taxEq]
  unfold flag Low
  dsimp only [w,v]; split <;> split <;> linarith

theorem discount280 {x c a b p q r} (h : Envelope x c a b p q r) (w v y z : Weight) :
    pay w (shift (port x 0) a) p + pay v (shift (port x 1) a) p +
    pay y (shift (port x 2) b) q + pay z (shift (port x 3) b) q +
    √(sq (port x 4)) + √(sq (port x 5)) + 3/70*(flag w + flag y)*r ≤ 3*r := by
  obtain ⟨k,hk⟩ := weights (port x 4)
  obtain ⟨l,hl⟩ := weights (port x 5)
  rw [← pay_zero] at hk hl
  have t := loose280 ![w,v,y,z,k,l] (radius_nn h) (budget h)
  have sum6 (f : Site → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    rw [show (univ : Finset Site) = {0,1,2,3,4,5} by native_decide]
    rw [sum_insert (by decide : (0:Site) ∉ ({1,2,3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (1:Site) ∉ ({2,3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (2:Site) ∉ ({3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (3:Site) ∉ ({4,5} : Finset Site))]
    rw [sum_insert (by decide : (4:Site) ∉ ({5} : Finset Site))]
    rw [sum_singleton]; ring
  rw [net,sum6] at t
  simp only [term,fan_tune] at t
  let u := tune x c a b p q
  have e0 : u 0 = x 0 + a := by simp (config := { decide := true }) [u,tune,unit]
  have e9 : u 9 = x 9 + b := by simp (config := { decide := true }) [u,tune,unit]
  have e14 : u 14 = x 14 := by simp (config := { decide := true }) [u,tune,unit]
  have e16 : u 16 = p := by simp (config := { decide := true }) [u,tune,unit]
  have e17 : u 17 = q := by simp (config := { decide := true }) [u,tune,unit]
  change (w.a * √(fan x 0) + w.c * |u 0| + rate w * |u 16|) + (v.a * √(fan x 1) + v.c * |u 0| + rate v * |u 16|) + (y.a * √(fan x 2) + y.c * |u 9| + rate y * |u 17|) + (z.a * √(fan x 3) + z.c * |u 9| + rate z * |u 17|) + (k.a * √(fan x 4) + k.c * |u 14| + rate k * 0) + (l.a * √(fan x 5) + l.c * |u 14| + rate l * 0) + 3/70*(flag w + flag y)*r ≤ 3*r at t
  rw [e0,e9,e14,e16,e17] at t
  simp only [port,shift,pay,abs_zero,mul_zero,add_zero,show joint 0 = 0 by rfl,show joint 1 = 0 by rfl,
    show joint 2 = 9 by rfl,show joint 3 = 9 by rfl,show joint 4 = 14 by rfl,show joint 5 = 14 by rfl] at hk hl ⊢
  linarith only [t,hk,hl]

theorem discount {x c a b p q r} (h : Envelope x c a b p q r) (w v y z : Weight) :
    pay w (shift (port x 0) a) p + pay v (shift (port x 1) a) p +
    pay y (shift (port x 2) b) q + pay z (shift (port x 3) b) q +
    √(sq (port x 4)) + √(sq (port x 5)) + 3/100*(flag w + flag y)*r ≤ 3*r := by
  have k := discount280 h w v y z
  have r0 := radius_nn h
  rcases mark w with a|a <;> rcases mark y with b|b <;> rw [a,b] at k ⊢ <;> linarith


end
end OpenRecursion.Math.Loop
