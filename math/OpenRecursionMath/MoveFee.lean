import OpenRecursionMath.MoveSupport
import OpenRecursionMath.GlueBalance

namespace OpenRecursion.Math.Move
open Finset
def joint (i : Site) : Col := if i.val < 2 then 0 else if i.val < 4 then 9 else 14
def tax (v : Z) (i : Site) : ℤ :=
  if i.val < 2 then |v 16| else if i.val < 4 then |v 17| else 0
def load (v : Z) (i : Site) : ℤ := ∑ j, if inc i j then v j ^ 2 else 0
def mult (u t : ℤ) := max 1 ((Nat.sqrt u.toNat : ℤ) - 3*t/2)
def cap (u t h : ℤ) :=
  let m := mult u t
  let k := (m+t)*(m+2*t)
  m+t+(u*(m+t)+h+k-1)/k
def charge (v : Z) (i : Site) := cap (load v i) (tax v i) ((v (joint i))^2 * tax v i)
def valid (v : Z) (i : Site) : Prop :=
  let m := mult (load v i) (tax v i)
  let t := tax v i
  0 < m ∧ 0 ≤ t ∧ load v i * (m+t) + v (joint i)^2 * t ≤
    (charge v i - m - t) * ((m+t)*(m+2*t))
instance (v i) : Decidable (valid v i) := by unfold valid; dsimp; infer_instance
def invoice (v : Z) := ∑ i, (20 * charge v i + tax v i)
abbrev S : ℤ := 80313433200

-- All values and rounding checks are made with integers.
set_option maxHeartbeats 0 in
theorem seeds_ok : ∀ s, (∀ i, valid (seed s) i) ∧ invoice (seed s) ≤ 120*S := by native_decide

def padZ (v : Glue.Z) : Z := fun i => if h : i.val < 17 then v ⟨_,h⟩ else 0
set_option maxHeartbeats 0 in
theorem faces_ok : ∀ s, (∀ i, valid (padZ (Glue.seed s)) i) ∧
    invoice (padZ (Glue.seed s)) ≤ 120*Glue.S := by native_decide

def rename (g : Generator) (i : Site) : Site :=
  if g.val = 3 then if i.val < 2 then i+2 else if i.val < 4 then i-2 else i
  else if i.val/2 = g.val then (if i.val%2 = 0 then i+1 else i-1) else i

theorem ren_ok : ∀ g i, rename g (rename g i) = i ∧
    src g (joint i) = joint (rename g i) ∧
    (∀ j, inc (rename g i) (src g j) = inc i j) := by native_decide
def ren (g : Generator) : Site ≃ Site :=
  ⟨rename g,rename g,fun i => (ren_ok g i).1,fun i => (ren_ok g i).1⟩

def Profile (v w : Z) (i j : Site) : Prop :=
  load v i = load w j ∧ tax v i = tax w j ∧
    v (joint i)^2 * tax v i = w (joint j)^2 * tax w j
theorem step_sq (g v j) : step g v j ^ 2 = v (src g j) ^ 2 := by
  unfold step; split <;> simp

theorem moves (g v i) : Profile (step g v) v i (ren g i) := by
  obtain ⟨_,e,h⟩ := ren_ok g i
  have t : tax (step g v) i = tax v (rename g i) := by
    fin_cases g <;> fin_cases i <;> first | rfl | exact abs_neg _
  refine ⟨?_,t,by rw [step_sq,e,t];rfl⟩
  unfold load
  apply Fintype.sum_equiv (perm g)
  intro j
  change _ = if inc (rename g i) (src g j) then _ else _
  rw [h,step_sq]; rfl

def OK (v : Z) (r : ℤ) := (∀ i, valid v i) ∧ invoice v ≤ 120*r
theorem preserve {v w : Z} {r} (e : Site ≃ Site) (h : ∀ i, Profile v w i (e i))
    (o : OK w r) : OK v r := by
  have c (i) : charge v i = charge w (e i) := by
    obtain ⟨l,t,d⟩ := h i
    unfold charge
    rw [d,l,t]
  constructor
  · intro i
    obtain ⟨l,t,d⟩ := h i
    unfold valid
    dsimp only
    rw [c,d,l,t]
    exact o.1 _
  · apply le_trans _ o.2
    exact le_of_eq (Fintype.sum_equiv e _ _ fun i => by rw [c,(h i).2.1])

theorem all_ok {v} (h : Known v) : OK v S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact seeds_ok _
  | act _ g ih => exact preserve (ren g) (moves g _) ih

end OpenRecursion.Math.Move
