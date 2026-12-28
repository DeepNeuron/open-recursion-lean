import OpenRecursionMath.LoopWitness
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section

def parity (s : State) := s.1 ^^ s.2
def jump (t : Input) := t 0 ^^ t 2

/-- Quotient by global reversal, retaining one accumulated orientation bit. -/
def transportPath : List X → Bool → Bool → Bool → ℝ → Prop
  | [],s,d,k,v => s = d ∧ k = false ∧ v = 0
  | x::xs,s,d,k,v => ∃ t, left t = s ∧ ∃ u,
      transportPath xs (right t) d (jump t ^^ k) u ∧ value x t + u = v

theorem orient_step (x t a) (h : left t = parity a) :
    ∃ u, incoming u = a ∧ right u = right t ∧ jump u = jump t ∧ value x u = value x t := by
  have e : ∀ t a, left t = parity a → incoming t = a ∨ incoming (reverseAll t) = a := by native_decide
  rcases e t a h with m|m
  · exact ⟨t,m,rfl,rfl,rfl⟩
  have d : ∀ t, right (reverseAll t) = right t ∧ jump (reverseAll t) = jump t := by native_decide
  exact ⟨_,m,(d t).1,(d t).2,invariant x t⟩

theorem lift_iff (xs a b v) :
    walk xs a b v ↔ transportPath xs (parity a) (parity b) (a.1 ^^ b.1) v := by
  induction xs generalizing a v with
  | nil =>
    rw [walk,transportPath]
    have e : ∀ a b : State, a = b ↔ parity a = parity b ∧ (a.1 ^^ b.1) = false := by native_decide
    rw [e,and_assoc]
  | cons x xs ih =>
    rw [walk,transportPath]
    have f : ∀ t b, (jump t ^^ ((incoming t).1 ^^ b)) = ((outgoing t).1 ^^ b) := by native_decide
    constructor
    · rintro ⟨t,rfl,u,g,rfl⟩
      refine ⟨t,rfl,u,?_,rfl⟩
      rw [f];exact (ih _ _).mp g
    rintro ⟨t,m,u,g,rfl⟩
    obtain ⟨s,rfl,i,j,k⟩ := orient_step x t a m
    refine ⟨s,rfl,u,?_,by rw [k]⟩
    rw [← i,← j,f] at g
    exact (ih _ _).mpr g

theorem holonomy (xs) : ClosedRing xs ↔ ∀ s v, transportPath xs s s false v → |v| ≤ 1 := by
  constructor
  · intro h s v p
    apply h (false,s) v
    rw [lift_iff];simpa [parity] using p
  intro h a v p
  rw [lift_iff] at p
  exact h (parity a) v (by simpa using p)

-- Three antiferromagnetic bonds with one global centering constant.
def bond : Z := ![0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def start : Z := ![0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0]
def twist := [four start,four bond,four bond]

theorem odd_twist : ClosedRing twist ∧ transportPath twist false false true 2 := by
  have a : ∀ t, testValue start t = if jump t then 4 else 0 := by native_decide
  have b : ∀ t, testValue bond t = if jump t then 2 else -2 := by native_decide
  have u (t) : value (four start) t = if jump t then 1 else 0 := by
    rw [four_eval _ _ (by native_decide),a];split <;> norm_num
  have w (t) : value (four bond) t = if jump t then 1/2 else -1/2 := by
    rw [four_eval _ _ (by native_decide),b];split <;> norm_num
  constructor
  · rw [holonomy]
    intro s v hv
    simp only [twist,transportPath] at hv
    obtain ⟨i,_,_,⟨j,_,_,⟨k,_,_,⟨_,h,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hv
    rw [u,w,w]
    cases ei : jump i <;> cases ej : jump j <;> cases ek : jump k <;>
      norm_num [ei,ej,ek] at h ⊢
  let t : Input := ![false,false,true,true,false,false]
  simp only [twist,transportPath]
  refine ⟨t,rfl,_,⟨t,rfl,_,⟨t,rfl,0,⟨rfl,rfl,rfl⟩,rfl⟩,rfl⟩,?_⟩
  rw [u,w,show jump t = true by rfl];norm_num
#print axioms holonomy
#print axioms odd_twist
end
end OpenRecursion.Math.Loop
