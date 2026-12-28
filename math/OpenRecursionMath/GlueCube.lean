import OpenRecursionMath.GlueDeficit

namespace OpenRecursion.Math.Glue
open Finset Walsh Coherence
noncomputable section

abbrev Node (I : Type) := Port ⊕ (I × Leaf)
abbrev Slot := Fin 14
abbrev Edge (I : Type) := Option (I × Slot)
def slot : Slot ↪ Six.Col :=
  ⟨fun j => ⟨j.val+1,by omega⟩,fun i j e => by
    have t : i.val+1 = j.val+1 := congrArg (fun k : Six.Col => k.val) e
    exact Fin.ext (Nat.succ.inj t)⟩

theorem sum_six (f : Six.Col → ℝ) :
    ∑ j, f j = f 15 + (f 0 + ∑ j, f (slot j)) := by
  rw [show (univ : Finset Six.Col) = insert 15 (insert 0 (univ.map slot)) by native_decide,
    sum_insert (by native_decide : (15:Six.Col) ∉ insert 0 (univ.map slot)),
    sum_insert (by native_decide : (0:Six.Col) ∉ univ.map slot),sum_map]

variable {I : Type}
def label : Node I → Site := Sum.elim terminal (fun p => site p.2)
def node (i : I) (a : Site) : Node I :=
  if h : a.val < 2 then .inl ⟨_,h⟩ else .inr (i,⟨a.val-2,by omega⟩)
def link (i : I) : Site ↪ Node I :=
  ⟨node i,Function.LeftInverse.injective (g := label) (by intro a; fin_cases a <;> rfl)⟩

theorem link_pr (i : I) (r : Leaf) : link i (site r) = Sum.inr (i,r) := by fin_cases r <;> rfl
theorem link_term (i : I) (k : Port) : link i (terminal k) = Sum.inl k := by fin_cases k <;> rfl

variable [DecidableEq I]
def masks : Edge I → Finset (Node I)
  | none => {Sum.inl 0,Sum.inl 1}
  | some (i,e) => (Six.edges (slot e)).map (link i)

theorem mem_pr (i j : I) (r : Leaf) (e : Slot) :
    Sum.inr (i,r) ∈ masks (some (j,e)) ↔ i = j ∧ site r ∈ Six.edges (slot e) := by
  by_cases h : i = j
  · subst i
    rw [← link_pr,masks,mem_map']
    simp
  simp only [masks,mem_map,h,false_and,iff_false]
  rintro ⟨a,_,eq⟩
  change node j a = _ at eq
  unfold node at eq
  split at eq
  · contradiction
  · simp [Ne.symm h] at eq

theorem mem_term (i : I) (k : Port) (e : Slot) :
    Sum.inl k ∈ masks (some (i,e)) ↔ terminal k ∈ Six.edges (slot e) := by
  rw [← link_term i,masks,mem_map']

theorem mask_size (e : Edge I) : (masks e).card = 2 := by
  have t : ∀ j, (Six.edges (slot j)).card = 2 := by native_decide
  match e with
  | none => simp [masks,show (0:Port) ≠ 1 by decide]
  | some (i,j) => rw [masks,card_map,t]

theorem masks_inj : Function.Injective (masks (I := I)) := by
  have active : ∀ j, ∃ r, site r ∈ Six.edges (slot j) := by native_decide
  have ne (i : I) (j : Slot) : masks (some (i,j)) ≠ masks none := by
    obtain ⟨r,hr⟩ := active j
    have m := (mem_pr i i r j).mpr ⟨rfl,hr⟩
    intro h; rw [h] at m; simp [masks] at m
  rintro (_|⟨i,j⟩) (_|⟨u,v⟩) h
  · rfl
  · exact (ne u v h.symm).elim
  · exact (ne i j h).elim
  obtain ⟨r,hr⟩ := active j
  have m := (mem_pr i i r j).mpr ⟨rfl,hr⟩
  rw [h,mem_pr] at m
  have e := m.1
  subst u
  rw [masks,masks,map_inj] at h
  rw [slot.injective (Six.distinct h)]

variable [Fintype I]
def coeff (x : I → X) : Edge I → ℝ
  | none => ∑ i, x i 0
  | some (i,j) => x i (incl (slot j))
def signal (x : I → X) := synth (fun j => chi (masks j)) (coeff x)
def output (x : I → X) (t : Cube (Node I)) := signal x t + ∑ i, x i 15

theorem assembled (x : I → X) (t : Cube (Node I)) :
    output x t = ∑ i, value (x i) (fun a => t (link i a)) := by
  have e (i : I) : (Six.edges 0).map (link i) = masks none := by
    rw [show Six.edges 0 = {0,1} by native_decide,map_insert,map_singleton]
    rfl
  unfold output signal synth
  rw [Fintype.sum_option,Fintype.sum_prod_type,coeff,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold value Six.value synth
  rw [sum_six]; dsimp only; rw [show Six.edges 15 = ∅ by native_decide,← e i]
  simp only [coeff,masks,chi,prod_map,prod_empty,mul_one,forget]
  rw [add_comm]; rfl

theorem physical [Nonempty I] (x : I → X) :
    (∀ t, |output x t| ≤ 1) ↔ Bounded x := by
  constructor
  · intro h t ht
    obtain ⟨a⟩ := ‹Nonempty I›
    let f : Cube (Node I) := Sum.elim (fun k => t a (terminal k)) (fun p => t p.1 (site p.2))
    have e (i : I) : (fun j => f (link i j)) = t i := by
      funext j
      fin_cases j
      · exact (ht a i).1
      · exact (ht a i).2
      all_goals rfl
    have l := h f
    rw [assembled] at l
    simpa only [e] using l
  intro h t
  rw [assembled]
  exact h _ (fun _ _ => ⟨rfl,rfl⟩)

end
end OpenRecursion.Math.Glue
