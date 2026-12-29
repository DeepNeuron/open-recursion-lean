import OpenRecursionMath.LoopFlat
namespace OpenRecursion.Math.Debt
open Move Loop Finset
def Test (v : Z) (r : ℤ) := (∑ i, tax v i) = 0 ∨ 35 * (∑ i, charge v i) ≤ 204*r ∨
  ((∑ i, charge v i) * 25 ≤ 147*r ∧ (∑ i, tax v i) = 2*r ∧
   ∀ i, tax v i = 0 ∨ (2*tax v i = r ∧ 4*load v i = 3*r^2 ∧
    4*v (joint i)^2 * tax v i = r^2 * tax v i ∧ 1000*charge v i ≥ 1469*r))
instance (v r) : Decidable (Test v r) := by unfold Test; infer_instance
set_option maxHeartbeats 0 in
theorem pass1 : ∀ i, Test (seed i) S := by native_decide
set_option maxHeartbeats 0 in
theorem pass2 : ∀ i, Test (padZ (Glue.seed i)) Glue.S := by native_decide

theorem move_test {v w : Z} {r} (e : Site ≃ Site) (h : ∀ i, Profile v w i (e i))
    (o : Test w r) : Test v r := by
  have c (i) : charge v i = charge w (e i) := by
    obtain ⟨l,t,d⟩ := h i
    unfold charge
    rw [d,l,t]
  unfold Test
  rw [Fintype.sum_equiv e _ (tax w) (fun i => (h i).2.1),Fintype.sum_equiv e _ (charge w) c]
  rcases o with z|z|⟨u,t,y⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl z)
  refine Or.inr (Or.inr ⟨u,t,fun i => ?_⟩)
  obtain ⟨a,b,d⟩ := h i
  rw [a,c, mul_assoc (4:ℤ) (v (joint i)^2),d,b]
  simpa only [mul_assoc] using y (e i)
theorem pass {v} (h : Known v) : Test v S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact pass1 _
  | act _ g ih => exact move_test (ren g) (moves g _) ih
theorem pass_face {v} (h : Glue.Known v) : Test (padZ v) Glue.S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact pass2 _
  | act _ g ih => exact move_test (oldPerm g) (face_move g _) ih

noncomputable section
def Marked (w : Site → Weight) := Low (w 0) ∨ Low (w 2)
theorem unit_cost (w : Site → Weight) {v r} (h : OK v r) (i) : 2 * (term (w i) (liftZ v) i + rate (w i) * tilt (liftZ v) i)
      ≤ (charge v i : ℝ) := by
    let m := mult (load v i) (tax v i)
    obtain ⟨p,n,d⟩ := h.1 i
    have z : (load v i : ℝ) * ((m : ℝ)+tax v i) + (v (joint i) : ℝ)^2 * tax v i ≤
        ((charge v i : ℝ)-m-tax v i)*(((m : ℝ)+tax v i)*(m+2*(tax v i : ℝ))) := by exact_mod_cast d
    rw [load_cast,total] at z
    have e := cost (w i) _ (liftZ v (joint i)) _ (m : ℝ) (charge v i : ℝ) (fan_nn (liftZ v) i)
      (by exact_mod_cast p) (show 0 ≤ (tax v i : ℝ) by exact_mod_cast n) z
    rw [term,rate,← tax_cast]; linarith only [e]

theorem spike {w : Weight} (h : Low w) {x : X} {i : Site} {r : ℝ}
    (hr : 0 < r) (a : 4*mass x i = 3*r^2) (b : 4*(x (joint i))^2 = r^2)
    (t : 2*tilt x i = r) :
    2*(term w x i + rate w * tilt x i) ≤ 283/200*r := by
  rw [total] at a
  have u := fan_nn x i
  have e : (term w x i)^2 ≤ (2*w.a^2+w.c^2)*(fan x i/2 + x (joint i)^2) := by
    unfold term
    have q := sq_nonneg (2*w.a*|x (joint i)|-w.c*√(fan x i))
    nlinarith only [q,congrArg (fun y => w.c^2*y) (Real.sq_sqrt u),
       congrArg (fun y => w.a^2*y) (Real.sq_sqrt u),
       congrArg (fun y => w.c^2*y) (sq_abs (x (joint i))),
       congrArg (fun y => w.a^2*y) (sq_abs (x (joint i)))]
  rw [show fan x i/2 + x (joint i)^2 = r^2/2 by linarith] at e
  unfold Low at h
  rw [show tilt x i = r/2 by linarith]
  unfold rate price
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [e,mul_le_mul_of_nonneg_right h (sq_nonneg r),
    sq_nonneg (term w x i - 707/1000*r),sq_nonneg r]

theorem improved {w : Site → Weight} (hw : Marked w) {v r} (hr : 0 < r) (h : OK v r) (k : Test v r) :
    Flat (liftZ v) ∨ net w (liftZ v) ≤ 102/35 * (r : ℝ) := by
  rcases k with k|k|⟨a,t,f⟩
  · left
    have z (i) : tax v i = 0 := (sum_eq_zero_iff_of_nonneg
      (s := univ) (fun i _ => (h.1 i).2.1)).mp k i (mem_univ _)
    have b : |v 16| = 0 := z 0
    have c : |v 17| = 0 := z 2
    simp [Flat,liftZ,abs_eq_zero.mp b,abs_eq_zero.mp c]
  · right
    have z := sum_le_sum (s := univ) fun i _ => unit_cost w h i
    rw [← mul_sum] at z
    have l : 35*(∑ i, (charge v i : ℝ)) ≤ 204*(r : ℝ) := by exact_mod_cast k
    unfold net; linarith
  right
  have both : 2*tax v 0 = r ∧ 2*tax v 2 = r := by
    have m : (∑ i, tax v i) = tax v 0 + tax v 0 + tax v 2 + tax v 2 := by
      rw [show (univ : Finset Site) = {0,1,2,3,4,5} by decide]
      simp (disch := decide) only [sum_insert,sum_singleton]
      change tax v 0 + (tax v 0 + (tax v 2 + (tax v 2 + (0 + 0)))) = _
      ring
    rcases f 0 with k|k <;> rcases f 2 with j|j <;> omega
  obtain ⟨i,lo,tx⟩ : ∃ i, Low (w i) ∧ 2*tax v i = r := by
    rcases hw with w|w
    · exact ⟨0,w,both.1⟩
    exact ⟨2,w,both.2⟩
  obtain ⟨b,c,d,e⟩ := (f i).resolve_left (by omega)
  have d' : 4*v (joint i)^2 = r^2 := mul_right_cancel₀ (by omega : tax v i ≠ 0) d
  have u : 4*mass (liftZ v) i = 3*(r:ℝ)^2 := by rw [← load_cast];exact_mod_cast c
  have z : 4*(liftZ v (joint i))^2 = (r:ℝ)^2 := by unfold liftZ;exact_mod_cast d'
  have j : 2*tilt (liftZ v) i = (r:ℝ) := by rw [← tax_cast];exact_mod_cast tx
  have m := spike lo (by exact_mod_cast hr : (0:ℝ) < r) u z j
  have l : 1000*(charge v i : ℝ) ≥ 1469*(r : ℝ) := by exact_mod_cast e
  have q := sum_le_sum (s := univ) fun k _ =>
    show 2 * (term (w k) (liftZ v) k + rate (w k) * tilt (liftZ v) k) ≤
      (charge v k : ℝ) - (if k=i then 54/1000*(r:ℝ) else 0) from by
        by_cases g : k=i
        · subst k;rw [if_pos rfl];linarith only [m,l]
        rw [if_neg g,sub_zero];exact unit_cost w h k
  rw [← mul_sum,sum_sub_distrib] at q
  simp only [sum_ite_eq',mem_univ,if_true] at q
  have y : (∑ i, (charge v i : ℝ))*25 ≤ 147*(r : ℝ) := by exact_mod_cast a
  unfold net;linarith [show (0:ℝ) < r by exact_mod_cast hr]

theorem improved_face {w} (hw : Marked w) (f) {v} (h : Glue.Known v) :
    Flat (orient f (liftZ (padZ v))) ∨ net w (orient f (liftZ (padZ v))) ≤ 102/35 * Glue.S := by
  have g : 0 < Glue.S := by norm_num [Glue.S]
  cases f
  · exact improved hw g (face_ok h) (pass_face h)
  simpa only [lift_step] using improved hw g (preserve (ren swap) (moves swap _) (face_ok h))
    (move_test (ren swap) (moves swap _) (pass_face h))
end
end OpenRecursion.Math.Debt
