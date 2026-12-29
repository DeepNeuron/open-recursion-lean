import OpenRecursionMath.MoveChain

namespace OpenRecursion.Math.Loop
open Move Finset
def Extra (v : Z) (r : ℤ) := (∑ i, tax v i) = 0 ∨ 25 * (∑ i, charge v i) ≤ 147*r
instance (v r) : Decidable (Extra v r) := by unfold Extra; infer_instance
set_option maxHeartbeats 0 in
theorem extra1 : ∀ i, Extra (seed i) S := by native_decide
set_option maxHeartbeats 0 in
theorem extra2 : ∀ i, Extra (padZ (Glue.seed i)) Glue.S := by native_decide

theorem transport {v w : Z} {r} (e : Site ≃ Site) (h : ∀ i, Profile v w i (e i))
    (o : Extra w r) : Extra v r := by
  have c (i) : charge v i = charge w (e i) := by
    obtain ⟨l,t,d⟩ := h i
    unfold charge
    rw [d,l,t]
  unfold Extra
  rw [Fintype.sum_equiv e _ (tax w) (fun i => (h i).2.1),Fintype.sum_equiv e _ (charge w) c]
  exact o
theorem extra {v} (h : Known v) : Extra v S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact extra1 _
  | act _ g ih => exact transport (ren g) (moves g _) ih
theorem extra_face {v} (h : Glue.Known v) : Extra (padZ v) Glue.S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact extra2 _
  | act _ g ih => exact transport (oldPerm g) (face_move g _) ih

noncomputable section
def Low (w : Weight) := 2*w.a^2+w.c^2 ≤ 1
def Cheap (w : Site → Weight) := ∃ i, Low (w i)
def rate (w : Weight) := price w - 1/40
def net (w : Site → Weight) (x : X) := ∑ i, (term (w i) x i + rate (w i) * tilt x i)
def Flat (x : X) := x 16 = 0 ∧ x 17 = 0

theorem reserve (w) {v r} (h : OK v r) (k : Extra v r) :
    Flat (liftZ v) ∨ net w (liftZ v) ≤ 147/50 * (r : ℝ) := by
  rcases k with k|k
  · left
    have f (i) : tax v i = 0 := (sum_eq_zero_iff_of_nonneg
      (s := univ) (fun i _ => (h.1 i).2.1)).mp k i (mem_univ _)
    have a : |v 16| = 0 := f 0
    have b : |v 17| = 0 := f 2
    simp [Flat,liftZ,abs_eq_zero.mp a,abs_eq_zero.mp b]
  right
  have aux (i) : 2 * (term (w i) (liftZ v) i + rate (w i) * tilt (liftZ v) i)
      ≤ (charge v i : ℝ) := by
    let m := mult (load v i) (tax v i)
    obtain ⟨p,n,d⟩ := h.1 i
    have z : (load v i : ℝ) * ((m : ℝ)+tax v i) + (v (joint i) : ℝ)^2 * tax v i ≤
        ((charge v i : ℝ)-m-tax v i)*(((m : ℝ)+tax v i)*(m+2*(tax v i : ℝ))) := by exact_mod_cast d
    rw [load_cast,total] at z
    have e := cost (w i) _ (liftZ v (joint i)) _ (m : ℝ) (charge v i : ℝ) (fan_nn (liftZ v) i)
      (by exact_mod_cast p) (show 0 ≤ (tax v i : ℝ) by exact_mod_cast n) z
    rw [term,rate,← tax_cast]; linarith only [e]
  have a := sum_le_sum (s := univ) fun i _ => aux i
  rw [← mul_sum] at a
  have l : 25*(∑ i, (charge v i : ℝ)) ≤ 147*(r : ℝ) := by exact_mod_cast k
  unfold net; linarith

theorem face_reserve (w f) {v} (h : Glue.Known v) :
    Flat (orient f (liftZ (padZ v))) ∨ net w (orient f (liftZ (padZ v))) ≤ 147/50 * Glue.S := by
  cases f
  · exact reserve w (face_ok h) (extra_face h)
  simpa only [lift_step] using reserve w (preserve (ren swap) (moves swap _) (face_ok h))
    (transport (ren swap) (moves swap _) (extra_face h))
end
end OpenRecursion.Math.Loop
