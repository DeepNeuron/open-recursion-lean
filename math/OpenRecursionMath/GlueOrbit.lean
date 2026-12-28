import OpenRecursionMath.GlueModel
import Mathlib.Tactic.FinCases

namespace OpenRecursion.Math.Glue
open Finset

inductive Orbit (s : Seed) : Z → Prop
  | root : Orbit s (seed s)
  | act {v} : Orbit s v → (g : Move) → Orbit s (step g v)

def Known (v : Z) := ∃ s, Orbit s v

theorem walk_mem {s v} (h : Orbit s v) (m n : ℕ) : Orbit s (walk m n v) := by
  induction m generalizing n with
  | zero => exact h
  | succ m ih =>
    rw [walk]
    split
    · exact h
    · exact .act (ih _) _

theorem dest_mem (k : ℕ) : Known (dest k) := ⟨_,walk_mem .root _ _⟩

theorem finite_known : {v | Known v}.Finite := by
  let f : Seed × Col × Bool → ℤ := fun (s,j,b) => if b then -seed s j else seed s j
  apply (Set.Finite.pi (t := fun _ : Col => Set.range f) (fun _ => Set.finite_range f)).subset
  rintro v ⟨s,h⟩
  change ∀ i : Col, i ∈ Set.univ → ∃ a, f a = v i
  induction h with
  | root => exact fun i _ => ⟨(s,i,false),rfl⟩
  | @act v h g ih =>
    intro i _
    obtain ⟨⟨a,j,b⟩,e⟩ := ih (src g i) (Set.mem_univ _)
    unfold step
    rw [← e]
    split
    · exact ⟨(a,j,!b),by cases b <;> simp [f]⟩
    · exact ⟨(a,j,b),rfl⟩

theorem maximal (b : X) : ∃ v, Known v ∧ ∀ u, Known u → ip b (point u) ≤ ip b (point v) := by
  have h : finite_known.toFinset.Nonempty :=
    ⟨seed 0, finite_known.mem_toFinset.mpr ⟨0,.root⟩⟩
  simpa using exists_max_image _ (fun v => ip b (point v)) h

theorem basic : ∀ g i, src g (src g i) = i ∧ minus g (src g i) = minus g i := by native_decide
def flipLeaf (g : Move) (i : Leaf) : Leaf :=
  if g.val ≥ 1 ∧ g.val ≤ 3 then
    if i.val+1 = g.val then i+1 else if i.val = g.val then i-1 else i
  else i

theorem sites : ∀ g i, flipLeaf g (flipLeaf g i) = i ∧
    ∀ j, inc (site (flipLeaf g i)) (src g j) = inc (site i) j := by native_decide

def perm (g : Move) : Col ≃ Col := ⟨src g, src g, fun i => (basic g i).1,fun i => (basic g i).1⟩
def leafPerm (g : Move) : Leaf ≃ Leaf :=
  ⟨flipLeaf g,flipLeaf g,fun i => (sites g i).1,fun i => (sites g i).1⟩

theorem twice (g : Move) (x : X) : turn g (turn g x) = x := by
  funext i
  simp only [turn,(basic g i).1,(basic g i).2]
  split <;> simp

theorem ip_turn (g : Move) (x y : X) : ip (turn g x) (turn g y) = ip x y := by
  apply Fintype.sum_equiv (perm g)
  intro i
  simp only [turn,perm,Equiv.coe_fn_mk]
  split <;> simp

theorem exchange (g : Move) (x y : X) : ip (turn g x) y = ip x (turn g y) := by
  simpa only [twice] using ip_turn g x (turn g y)

theorem lift_step (g : Move) (v : Z) : liftZ (step g v) = turn g (liftZ v) := by
  funext i
  cases e : minus g i <;> simp [step,turn,liftZ,e]

theorem point_step (g : Move) (v : Z) : point (step g v) = turn g (point v) := by
  funext i
  simp only [point,Pi.smul_apply,lift_step,turn,smul_eq_mul]
  split <;> simp

theorem box_turn (g : Move) {x : X} (h : Box rows x) : Box rows (turn g x) := by
  have m : ∀ g, rows.all (fun a => rows.contains (step g a)) = true := by native_decide
  intro a ha
  rw [← exchange,← lift_step]
  exact h _ (List.contains_iff_mem.mp (List.all_eq_true.mp (m g) _ ha))

theorem box_mem {s v} (h : Orbit s v) : Box rows (point v) := by
  induction h with
  | root =>
    have m : ∀ s, rows.all (fun a => decide (dot a (seed s) ≤ 232792560)) = true := by native_decide
    intro a ha
    have l : (dot a (seed s) : ℝ) ≤ 232792560 := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (m s) a ha)
    rw [point,ip_mul,← dot_cast]
    linarith
  | act _ g ih => rw [point_step]; exact box_turn g ih

def MaxPrinciple := ∀ x, Box rows x → ∀ b : X, ∃ v, Known v ∧ ip b x ≤ ip b (point v)

end OpenRecursion.Math.Glue
