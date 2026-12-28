import OpenRecursionMath.LoopBound
import OpenRecursionMath.MoveExamples
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section

def gate : Z := ![0,1,-1,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0]
def trio := [four gate,four gate,four gate]
theorem eval_gate (t) : value (four gate) t = (testValue gate t : ℝ)/4 :=
  four_eval gate t (by native_decide)

theorem gate_rule (t) : |value (four gate) t| ≤ 1 ∧
    (value (four gate) t ≠ 0 → left t = false ∧ right t = true) := by
  have g : ∀ t, |testValue gate t| ≤ 4 ∧
      (testValue gate t ≠ 0 → left t = false ∧ right t = true) := by native_decide
  rw [eval_gate]
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast (g t).1
  intro h
  exact (g t).2 (by intro e; simp [e] at h)

theorem exclude {t u} (h : incoming u = outgoing t) :
    value (four gate) t = 0 ∨ value (four gate) u = 0 := by
  by_contra! bad
  have e : left u = right t := congrArg (fun s : State => s.1 ^^ s.2) h
  rw [((gate_rule u).2 bad.2).1,((gate_rule t).2 bad.1).2] at e
  contradiction

theorem closed_trio : ClosedRing trio := by
  intro a v h
  simp only [trio,walk] at h
  obtain ⟨t,rfl,_,⟨u,b,_,⟨s,c,_,⟨d,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rcases exclude b with i|i
  · rcases exclude c with j|j
    · simpa [i,j] using (gate_rule s).1
    simpa [i,j] using (gate_rule u).1
  rcases exclude d.symm with j|j
  · simpa [i,j] using (gate_rule t).1
  simpa [i,j] using (gate_rule s).1

theorem open_trio : OpenAt trio 2 ∧ ∀ R, OpenAt trio R → 2 ≤ R := by
  constructor
  · intro a b v h
    simp only [trio,walk] at h
    obtain ⟨t,_,_,⟨u,b',_,⟨s,_,_,⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
    rw [add_zero]
    rcases exclude b' with i|i
    · rw [i,zero_add]
      exact (abs_add_le _ _).trans (by linarith [(gate_rule u).1,(gate_rule s).1])
    rw [i,zero_add]
    exact (abs_add_le _ _).trans (by linarith [(gate_rule t).1,(gate_rule s).1])
  intro R h
  let t : Input := ![false,false,false,true,false,false]
  let u : Input := ![false,true,false,false,false,false]
  have w : walk trio (incoming t) (outgoing t) 2 := by
    simp only [trio,walk]
    refine ⟨t,rfl,_,⟨u,rfl,_,⟨t,rfl,0,⟨rfl,rfl⟩,rfl⟩,rfl⟩,?_⟩
    rw [eval_gate,eval_gate,show testValue gate t = 4 by native_decide,
      show testValue gate u = 0 by native_decide]
    norm_num
  simpa using h _ _ _ w

theorem sharp_ring : ClosedRing trio ∧ Canonical trio ∧ energy trio = 3/4 ∧
    ratio trio = 16/9 ∧ ¬ OpenAt trio 1 := by
  refine ⟨closed_trio,?_,?_,?_,fun h => absurd (open_trio.2 1 h) (by norm_num)⟩
  · intro x hx
    simp [trio] at hx
    rw [hx];norm_num [four,liftZ,gate]
  all_goals
    have f : ∀ i, spokeZ gate i = if i = 4 ∨ i = 5 then 0 else 2 := by native_decide
    have e : ∀ i, gate (joint i) = 0 := by native_decide
    simp only [trio,ratio,energy,ringNodes,blocks,block,List.cons_append,List.nil_append,
      maxSq,port_data,join,Move.sq,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,e,f]
    simp (config := {decide := true})
    norm_num
#print axioms sharp_ring
end
end OpenRecursion.Math.Loop
