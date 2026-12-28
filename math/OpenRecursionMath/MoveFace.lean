import OpenRecursionMath.MoveRows
namespace OpenRecursion.Math.Move
open Finset
def oldSite (g : Glue.Move) (i : Site) : Site :=
  if g.val = 0 then rename 0 i
  else if 1 ≤ g.val ∧ g.val ≤ 3 then
    if i.val = g.val+1 then i+1 else if i.val = g.val+2 then i-1 else i
  else i
theorem old_ok : ∀ g i, oldSite g (oldSite g i) = i ∧
    (∀ j, inc (oldSite g i) (Glue.src g j).castSucc = inc i j.castSucc) ∧
    (i.val < 2 ↔ (oldSite g i).val < 2) := by native_decide
def oldPerm (g : Glue.Move) : Site ≃ Site :=
  ⟨oldSite g,oldSite g,fun i => (old_ok g i).1,fun i => (old_ok g i).1⟩

def up : Glue.Col ↪ Col := ⟨Fin.castSucc,fun _ _ e => Fin.ext (congrArg (fun j : Col => j.val) e)⟩
theorem sum18 {R : Type} [AddCommMonoid R] (f : Col → R) :
    ∑ i, f i = f 17 + ∑ j : Glue.Col, f j.castSucc := by
  have e : (univ : Finset Col) = insert 17 (univ.map up) := by native_decide
  rw [e,sum_insert (by native_decide : (17:Col) ∉ univ.map up),sum_map]
  rfl
theorem pad_load (v i) : load (padZ v) i =
    ∑ j, if inc i (Fin.castSucc (n:=17) j) then (v j)^2 else 0 := by
  rw [load,sum18]
  simp [padZ,show (17 : Col).val = 17 by rfl]
theorem pad_tax (v i) : tax (padZ v) i = if i.val < 2 then |v 16| else 0 := by
  have e : padZ v 17 = 0 := rfl
  have u : padZ v 16 = v 16 := rfl
  simp [tax,e,u]

theorem face_move (g v i) : Profile (padZ (Glue.step g v)) (padZ v) i (oldPerm g i) := by
  have r : ∀ g, Glue.src g 16 = 16 ∧ Glue.src g 0 = 0 := by native_decide
  have a : |Glue.step g v 16| = |v 16| := by unfold Glue.step; rw [(r g).1]; split <;> simp
  obtain ⟨_,e,t⟩ := old_ok g i
  have b : tax (padZ (Glue.step g v)) i = tax (padZ v) (oldPerm g i) := by
    rw [pad_tax,pad_tax,a]; exact if_congr t rfl rfl
  refine ⟨?_,b,?_⟩
  · rw [pad_load,pad_load]
    apply Fintype.sum_equiv (Glue.perm g)
    intro j
    change _ = if inc (oldSite g i) (Glue.src g j).castSucc then v (Glue.src g j)^2 else 0
    rw [e]; unfold Glue.step; split <;> simp
  · rw [b,pad_tax]
    by_cases m : i.val < 2
    · have n : (oldPerm g i).val < 2 := t.mp m
      simp only [joint,if_pos m,if_pos n]
      change Glue.step g v 0 ^ 2 * _ = v 0 ^ 2 * _
      unfold Glue.step; rw [(r g).2]; split <;> simp
    simp [show ¬ (oldPerm g i).val < 2 from mt t.mpr m]

theorem face_ok {v} (h : Glue.Known v) : OK (padZ v) Glue.S := by
  obtain ⟨s,h⟩ := h
  induction h with
  | root => exact faces_ok _
  | act _ g ih => exact preserve (oldPerm g) (face_move g _) ih

noncomputable section
def pad (v : Glue.X) : X := fun i => if h : i.val < 17 then v ⟨_,h⟩ else 0
def drop (x : X) : Glue.X := fun j => x j.castSucc
theorem pad_cast (v) : pad (Glue.liftZ v) = liftZ (padZ v) := by
  funext i; cases i using Fin.lastCases <;> simp [liftZ,padZ,pad,Glue.liftZ,show (17 : Col).val = 17 by rfl]
theorem pad_drop {x} (e : (x : X) 17 = 0) : pad (drop x) = x := by
  funext i; cases i using Fin.lastCases
  · exact e.symm
  simp [pad,drop]
theorem ip_pad (b x) : ip b (pad x) = Glue.ip (drop b) x := by
  rw [ip,sum18];simp [pad,Glue.ip,drop,show (17 : Col).val = 17 by rfl]
def Budget (r : ℝ) (x : X) := ∀ a ∈ rows, ip (liftZ a) x ≤ r
theorem drop_budget {x r} (h : Budget r x) (e : x 17 = 0) : Glue.Budget r (drop x) := by
  intro u hu
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hu
  have a := h _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  rw [← pad_drop e,ip_pad] at a
  exact a

theorem regular {x r} (h : Budget r x) (hr : 0 < r) (e : x 17 = 0) (d : x 16 = 0) :
    ∑ i, √(mass x i) ≤ 3*r := by
  have l := Glue.balanced_scaled hr (drop_budget h e) (show drop x 16 = 0 from d)
  have eq (i) : mass x i = Glue.square (drop x) (Glue.inc i) := by
    have m : ∀ i j, inc i (Fin.castSucc (n:=17) j) = Glue.inc i j := by native_decide
    have z : ∀ i, inc i (17) = false := by native_decide
    rw [mass,sum18];simp [m,z,Glue.square,drop]
  simp_rw [eq]
  rw [Glue.sum_site]
  simp_rw [Glue.terminal_mass]
  exact l
end
end OpenRecursion.Math.Move
