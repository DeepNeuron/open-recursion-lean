import OpenRecursionMath.LoopWitness
import OpenRecursionMath.DebtSpokes
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

open Move Loop

def hadamard : Z := ![0,2,2,0,0,2,-2,0,0,0,0,0,0,0,0,0,0,0]
def blank : Z := fun _ => 0
def padded (v : Z) := [four v,four blank,four blank,four blank]

theorem valid_pad {v} (h : ∀ t, |testValue v t| ≤ 4)
    (e : v 0 = 0 ∧ v 16 = 0 ∧ v 17 = 0) :
    Canonical (padded v) ∧ ClosedRing (padded v) := by
  constructor
  · intro x hx
    simp [padded] at hx
    rcases hx with rfl|rfl <;> simp [four,liftZ,e.1,blank]
  have z (t) : value (four blank) t = 0 := by
    rw [four_eval _ _ (by native_decide)]
    have m : ∀ s, testValue blank s = 0 := by native_decide
    simp [m]
  intro a b hb
  simp only [padded,Loop.walk] at hb
  obtain ⟨s,_,_,⟨t,_,_,⟨u,_,_,⟨j,_,_,⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hb
  simp only [z,zero_add,add_zero]
  rw [four_eval _ _ e.2,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
    div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h s

theorem padded_scores {v} (b : ∀ i, v (joint i) = 0) (f : Site → ℤ)
    (e : ∀ i, spokeZ v i = f i) :
    ratio (padded v) =
    let t := fun i => (f i:ℝ)/16
    4*max (t 4) (max (t 5) (max (t 2) (max (t 3) (max 0 (max (t 0) (max (t 1) 0)))))) /
      ((t 4 + (t 5 + (t 2 + (t 3 + (t 0 + t 1)))))/2)^2 := by
  have z : ∀ i, spokeZ blank i = 0 := by native_decide
  have a : ∀ i, blank (joint i) = 0 := by native_decide
  simp [padded,ratio,Loop.energy,ringNodes,blocks,block,maxSq,port_data,join,Move.sq,z,a,b,e]

theorem cross_tight : ClosedRing (padded hadamard) ∧ ratio (padded hadamard) = 2 := by
  refine ⟨(valid_pad (v:=hadamard) (by native_decide) (by native_decide)).2,?_⟩
  rw [padded_scores (by native_decide) (fun i => if i = 4 ∨ i = 5 then 0 else 8) (by native_decide)]
  simp (config := {decide := true});norm_num

theorem private_control : ClosedRing (padded triangle) ∧ ratio (padded triangle) = 16/9 := by
  refine ⟨(valid_pad (v:=triangle) (by native_decide) (by native_decide)).2,?_⟩
  rw [padded_scores (by native_decide) (fun _ => 4) (by native_decide)]
  norm_num

#print axioms cross_tight
#print axioms private_control
end
end OpenRecursion.Math.Debt
