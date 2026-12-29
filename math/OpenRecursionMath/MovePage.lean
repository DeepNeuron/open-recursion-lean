import OpenRecursionMath.MovePort
import OpenRecursionMath.GlueSectors
namespace OpenRecursion.Math.Move
open Finset
noncomputable section
abbrev Input := Site → Bool
def left (t : Input) := t 0 ^^ t 1
def right (t : Input) := t 2 ^^ t 3
abbrev sign := Walsh.sign
def value (x : X) := Glue.value (drop x)
def tune (x : X) (c a b p q : ℝ) :=
  x + c • unit 15 + a • unit 0 + b • unit 9 + (p-x 16) • unit 16 + (q-x 17) • unit 17
def Envelope (x : X) (c a b p q r : ℝ) :=
  ∀ t : Input, |value x t + c + a * sign (left t) + b * sign (right t)| ≤
    r + p * sign (left t) + q * sign (right t)
theorem raw (x t s) :
    ip (liftZ (row t s)) x = sign s * value x t - sign (left t)*x 16 - sign (right t)*x 17 := by
  have e : ∀ t s j, row t s (Fin.castSucc (n:=17) j) = Glue.row t s j := by native_decide
  have g : ∀ t s, row t s 17 = -(if right t then -1 else 1) := by native_decide
  have z : ∀ t, Glue.sector t = if left t then -1 else 1 := by native_decide
  have f : ip (liftZ (row t s)) x =
      (row t s 17 : ℝ)*x 17 + Glue.ip (Glue.liftZ (Glue.row t s)) (drop x) := by
    rw [ip,sum18];simp only [liftZ,e,drop,Glue.ip,Glue.liftZ]
  rw [f,Glue.row_spec,z,g]
  unfold sign Walsh.sign value Glue.value
  change _ + (-_ * x 16 + _) = _
  split_ifs <;> push_cast <;> ring

theorem budget {x c a b p q r} (h : Envelope x c a b p q r) : Budget r (tune x c a b p q) := by
  have m : ∀ t s, row t s 15 = (if s then -1 else 1) ∧
      row t s 0 = row t s 15 * (if left t then -1 else 1) ∧
      row t s 9 = row t s 15 * (if right t then -1 else 1) ∧
      row t s 16 = -(if left t then -1 else 1) ∧ row t s 17 = -(if right t then -1 else 1) := by
    native_decide
  have aux (t s) : ip (liftZ (row t s)) (tune x c a b p q) ≤ r := by
    obtain ⟨e,d,f,g,k⟩ := m t s
    have u (i) : ip (liftZ (row t s)) (unit i) = (row t s i : ℝ) := by rw [ip_symm,ip_unit];rfl
    simp only [tune,add_ip,ip_mul,raw,u,d,f,g,k,e]
    have y := abs_le.mp (h t)
    cases s <;> cases j : left t <;> cases l : right t <;>
       simp [sign, Walsh.sign,j,l] at y ⊢ <;> linarith
  intro u hu
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hu
  exact aux _ _

theorem radius_nn {x c a b p q r} (h : Envelope x c a b p q r) : 0 ≤ r := by
  have e (t) := (abs_nonneg _).trans (h t)
  have u := e (fun _ => false)
  have v := e (fun i => decide (i = 1 ∨ i = 3))
  change 0 ≤ r + p * 1 + q * 1 at u
  change 0 ≤ r + p * (-1) + q * (-1) at v
  linarith

theorem fan_tune (x c a b p q i) : fan (tune x c a b p q) i = fan x i := by
  have u : ∀ i j, filterRow i j = true → j ≠ 15 ∧ j ≠ 0 ∧ j ≠ 9 ∧ j ≠ 16 ∧ j ≠ 17 := by native_decide
  apply sum_congr rfl;intro j _
  cases e : filterRow i j
  · rfl
  obtain ⟨u1,u2,u3,u4,u5⟩ := u i j e
  simp [tune,unit,u1,u2,u3,u4,u5]

theorem page {x c a b p q r} (h : Envelope x c a b p q r) (w v y z : Weight) :
    fee w (shift (port x 0) a) p + fee v (shift (port x 1) a) p +
    fee y (shift (port x 2) b) q + fee z (shift (port x 3) b) q +
    √(sq (port x 4)) + √(sq (port x 5)) ≤ 3*r := by
  obtain ⟨k,hk⟩ := weights (port x 4)
  obtain ⟨l,hl⟩ := weights (port x 5)
  have t := local_price ![w,v,y,z,k,l] (radius_nn h) (budget h)
  have sum6 (f : Site → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    rw [show (univ : Finset Site) = {0,1,2,3,4,5} by native_decide]
    rw [sum_insert (by decide : (0:Site) ∉ ({1,2,3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (1:Site) ∉ ({2,3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (2:Site) ∉ ({3,4,5} : Finset Site))]
    rw [sum_insert (by decide : (3:Site) ∉ ({4,5} : Finset Site))]
    rw [sum_insert (by decide : (4:Site) ∉ ({5} : Finset Site))]
    rw [sum_singleton]; ring
  rw [bill,sum6] at t
  simp only [term,fan_tune] at t
  let u := tune x c a b p q
  have e0 : u 0 = x 0 + a := by simp (config := { decide := true }) [u,tune,unit]
  have e9 : u 9 = x 9 + b := by simp (config := { decide := true }) [u,tune,unit]
  have e14 : u 14 = x 14 := by simp (config := { decide := true }) [u,tune,unit]
  have e16 : u 16 = p := by simp (config := { decide := true }) [u,tune,unit]
  have e17 : u 17 = q := by simp (config := { decide := true }) [u,tune,unit]
  change (w.a * √(fan x 0) + w.c * |u 0| + price w * |u 16|) + (v.a * √(fan x 1) + v.c * |u 0| + price v * |u 16|) + (y.a * √(fan x 2) + y.c * |u 9| + price y * |u 17|) + (z.a * √(fan x 3) + z.c * |u 9| + price z * |u 17|) + (k.a * √(fan x 4) + k.c * |u 14| + price k * 0) + (l.a * √(fan x 5) + l.c * |u 14| + price l * 0) ≤ 3*r at t
  rw [e0,e9,e14,e16,e17] at t
  simp only [port,shift,fee,abs_zero,mul_zero,add_zero,show joint 0 = 0 by rfl,show joint 1 = 0 by rfl,
    show joint 2 = 9 by rfl,show joint 3 = 9 by rfl,show joint 4 = 14 by rfl,show joint 5 = 14 by rfl] at hk hl ⊢
  linarith only [t,hk,hl]

end
end OpenRecursion.Math.Move
