import OpenRecursionMath.MoveFace
import OpenRecursionMath.MoveChecked
namespace OpenRecursion.Math.Move
open Finset
noncomputable section
def Good (D : X → Prop) (b : X) := ∀ x r, 0 < r → Budget r x → D x → ip b x ≤ 3*r
def Closed (D : X → Prop) := ∀ x y : X, D x → D y → ∀ p q : ℝ, 0 < p → 0 < q → D (p • x + q • y)
theorem add_ip (b x y) : ip b (x+y) = ip b x + ip b y := by simp [ip,mul_add,sum_add_distrib]
theorem mix {x y r s} (hx : Budget r x) (hy : Budget s y) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Budget (p*r+q*s) (p • x + q • y) := by
  intro a ha
  rw [add_ip,ip_mul,ip_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx a ha) hp.le) (mul_le_mul_of_nonneg_left (hy a ha) hq.le)

/-- Cutting a cone by a sign constraint only introduces its zero face.
A strict violation pays for a linear correction on the other side. -/
theorem clip {D : X → Prop} (cl : Closed D) (g b : X)
    (face : Good (fun x => D x ∧ ip g x = 0) b)
    (next : ∀ c, (∀ y r, 0 < r → Budget r y → D y → ip g y < 0 → ip c y ≤ 3*r) →
      (∀ y, 0 ≤ ip g y → ip c y ≤ ip b y) → Good D c) :
    Good (fun x => D x ∧ 0 ≤ ip g x) b := by
  intro x r hr hx hd
  by_contra! bad
  have p : 0 < ip g x := hd.2.lt_of_ne fun e => not_le_of_gt bad (face _ _ hr hx ⟨hd.1,e.symm⟩)
  let t := (ip b x - 3*r)/ip g x / 2
  have t0 : 0 < t := by unfold t; exact half_pos (div_pos (sub_pos.mpr bad) p)
  have ht : 2*t*ip g x = ip b x - 3*r := by unfold t; field_simp; ring
  have a : Good D (b + (-t) • g) := by
    apply next
    · intro y s hs hy dy neg
      have q := neg_pos.mpr neg
      have e := face _ _ (add_pos (mul_pos q hr) (mul_pos p hs)) (mix hx hy q p)
        ⟨cl _ _ hd.1 dy _ _ q p,by rw [add_ip,ip_mul,ip_mul];ring⟩
      rw [add_ip,ip_mul,ip_mul] at e
      rw [ip_aff]
      apply le_of_mul_le_mul_left _ p
      linarith only [e,congrArg (fun z => z * ip g y) ht,
        mul_neg_of_pos_of_neg (sub_pos.mpr bad) neg]
    · intro y h; rw [ip_aff]; linarith [mul_nonneg t0.le h]
  have e := a _ _ hr hx hd.1
  rw [ip_aff] at e; linarith

theorem from_interior (b : X) (h : ∀ v, Known v → ip b (liftZ v) ≤ 3*S) :
    Good (fun _ => True) b := by
  intro x r hr hx _
  have hh : ∀ v, Known v → ip b (point v) ≤ 3 := by
    intro v hv
    have e := h v hv
    norm_num [S] at e
    rw [point,ip_mul]; linarith
  have e : Box rows (r⁻¹ • x) := by
    intro a ha
    rw [ip_mul,← div_eq_inv_mul,div_le_iff₀ hr,one_mul]
    exact hx a ha
  have l := domination checked b 3 hh _ e
  rwa [ip_mul,← div_eq_inv_mul,div_le_iff₀ hr] at l

theorem known_budget {v} (h : Known v) : Budget S (liftZ v) := by
  obtain ⟨s,h⟩ := h
  intro a ha
  have e := box_mem h a ha
  rw [point,ip_mul] at e; norm_num [S]; linarith

def swap : Generator := 3
theorem swap_budget {x r} (h : Budget r x) : Budget r (turn swap x) := by
  have m : rows.all (fun a => rows.contains (step swap a)) = true := by native_decide
  intro a ha
  rw [← exchange,← lift_step]
  exact h _ (List.contains_iff_mem.mp (List.all_eq_true.mp m _ ha))

def Face (x : X) := x 17 = 0
theorem face_transfer (b : X) (h : ∀ v, Glue.Known v → ip b (liftZ (padZ v)) ≤ 3*Glue.S) :
    Good Face b := by
  intro x r hr hx e
  have a := Glue.transfer (b := drop b) (fun v hv => by rw [← ip_pad,pad_cast]; exact h v hv)
    hr.le (drop_budget hx e)
  rwa [← ip_pad,pad_drop e] at a

theorem face_budget {v} (h : Glue.Known v) : Budget Glue.S (liftZ (padZ v)) := by
  rw [← pad_cast]; intro a ha
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
  rw [ip_pad]
  have a := Glue.budget_known h _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  exact a
end
end OpenRecursion.Math.Move
