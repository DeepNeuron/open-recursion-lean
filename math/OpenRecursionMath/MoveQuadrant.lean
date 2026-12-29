import OpenRecursionMath.MoveSlice
namespace OpenRecursion.Math.Move
open Finset
noncomputable section
def orient (f : Bool) (x : X) := if f then turn swap x else x
def axis (f : Bool) : Col := if f then 17 else 16
theorem oriented (f x) : orient f (orient f x) = x := by cases f <;> simp [orient,twice]
theorem orient_ip (f x y) : ip (orient f x) (orient f y) = ip x y := by cases f <;> simp [orient,ip_turn]
theorem orient_budget (f) {x r} (h : Budget r x) : Budget r (orient f x) := by
  cases f; exact h;exact swap_budget h
theorem axes (f x) : orient f x 16 = x (axis f) ∧ orient f x 17 = x (axis (!f)) := by
  cases f <;> exact ⟨rfl,rfl⟩
theorem oriented_ok (w f) {v} (h : Glue.Known v) :
    bill w (orient f (liftZ (padZ v))) ≤ 3*Glue.S := by
  cases f
  · exact bill_ok w (face_ok h)
  simpa only [lift_step] using bill_ok w (preserve (ren swap) (moves swap _) (face_ok h))
theorem zero_ok (w x r) (hr : 0 < r) (hx : Budget r x) (a : x 16 = 0) (b : x 17 = 0) :
    bill w x ≤ 3*r := by
  apply le_trans _ (regular hx hr b a)
  apply sum_le_sum
  intro i _
  simpa [tilt,a,b] using weak (w i) x i

def side (g x : X) := 0 ≤ ip g x
def onAxis (g : X) (j : Col) := ∀ x, ip g x = 0 ↔ x j = 0
theorem plane (f : Bool) (g b w) (ag : onAxis g (axis f))
    (h : ∀ x, x (axis (!f)) = 0 → side g x → ip b x ≤ bill w x) :
    Good (fun x => x (axis (!f)) = 0 ∧ side g x) b := by
  have cl : Closed (fun x => x (axis (!f)) = 0) := by
    intro x y a c p q _ _;simp [a,c]
  apply clip cl
  · intro x r hr hx e
    have a := (ag x).mp e.2
    have c := e.1
    apply le_trans (h x c (le_of_eq e.2.symm))
    cases f
    · exact zero_ok w x r hr hx a c
    exact zero_ok w x r hr hx c a
  intro d neg pos x r hr hx he
  have z : Good Face (orient f d) := by
    apply face_transfer
    intro v hv
    let y := liftZ (padZ v)
    have e : orient f y (axis (!f)) = 0 := by
      rw [← (axes f (orient f y)).2,oriented]
      change ((padZ v 17 : ℤ) : ℝ) = 0
      rw [show padZ v 17 = 0 by rfl];simp
    have eip : ip (orient f d) y = ip d (orient f y) := by
      rw [← orient_ip f d (orient f y),oriented]
    change ip (orient f d) y ≤ _
    rw [eip]
    rcases lt_or_ge (ip g (orient f y)) 0 with t|t
    · exact neg _ _ (by norm_num [Glue.S]) (orient_budget f (face_budget hv)) e t
    exact (pos _ t).trans ((h _ e t).trans (oriented_ok w f hv))
  rw [← orient_ip f d x]
  exact z _ _ hr (orient_budget f hx) ((axes f x).2.trans he)

theorem quadrant (b g k w) (ag : onAxis g 16) (ak : onAxis k 17)
    (h : ∀ y, side g y → side k y → ip b y ≤ bill w y) :
    Good (fun x => side g x ∧ side k x) b := by
  have cl : Closed (side g) := by
    intro x y a d p q hp hq
    rw [side,add_ip,ip_mul,ip_mul]
    exact add_nonneg (mul_nonneg hp.le a) (mul_nonneg hq.le d)
  apply clip cl
  · intro x r hr hx e
    exact plane false g b w ag (fun y a d => h y d (le_of_eq ((ak y).mpr a).symm))
      x r hr hx ⟨(ak x).mp e.2,e.1⟩
  intro c nk pk
  have trivialClosed : Closed (fun _ => True) := by unfold Closed; intros;trivial
  have p : Good (fun x => True ∧ 0 ≤ ip g x) c := by
    apply clip trivialClosed
    · intro x r hr hx e
      rcases lt_or_ge (ip k x) 0 with t|t
      · exact nk x r hr hx (le_of_eq e.2.symm) t
      exact (pk x t).trans (plane true k b w ak (fun y a d => h y (le_of_eq ((ag y).mpr a).symm) d)
        x r hr hx ⟨(ag x).mp e.2,t⟩)
    intro d ng pg
    apply from_interior
    intro v hv
    have r : (0 : ℝ) < S := by norm_num [S]
    rcases lt_or_ge (ip g (liftZ v)) 0 with a|a
    · exact ng _ _ r (known_budget hv) trivial a
    apply le_trans (pg _ a)
    rcases lt_or_ge (ip k (liftZ v)) 0 with t|t
    · exact nk _ _ r (known_budget hv) a t
    exact (pk _ t).trans ((h _ a t).trans (bill_ok w (all_ok hv)))
  exact fun x r hr hx a => p _ _ hr hx ⟨trivial,a⟩
end
end OpenRecursion.Math.Move
