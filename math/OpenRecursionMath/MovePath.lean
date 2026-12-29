import OpenRecursionMath.MovePage
namespace OpenRecursion.Math.Move
open Finset
noncomputable section
open scoped Classical
inductive Path
  | last (x : X)
  | more (x : X) (tail : Path)

-- Actual shared bits, without any quotient.
def Attain : Path → Bool → Bool → ℝ → Prop
  | .last x, a,b,y => ∃ t : Input, t 0 = a ∧ t 1 = b ∧ value x t = y
  | .more x l, a,b,y => ∃ t : Input, t 0 = a ∧ t 1 = b ∧
      ∃ z, Attain l (t 2) (t 3) z ∧ value x t + z = y
def Bounded (l : Path) := ∀ a b y, Attain l a b y → |y| ≤ 1

def choices (s : Bool) := univ.filter fun t : Input => left t = s
def outputs : Path → Bool → Finset ℝ
  | .last x,s => (choices s).image (value x)
  | .more x l,s => (choices s).biUnion fun t =>
      (outputs l (right t)).image fun z => value x t + z

def reverseAll (t : Input) : Input := fun i => !(t i)
theorem invariant (x t) : value x (reverseAll t) = value x t := by
  have e : ∀ t, Glue.row (reverseAll t) false = Glue.row t false := by native_decide
  have u := congrArg (fun v => Glue.ip (Glue.liftZ v) (drop x)) (e t)
  dsimp only at u
  rw [Glue.row_spec,Glue.row_spec] at u
  have m : ∀ t, Glue.sector (reverseAll t) = Glue.sector t := by native_decide
  rw [m] at u
  simpa [value,Glue.value,Walsh.sign] using u

theorem align (x : X) (a b : Bool) (t) (h : left t = (a ^^ b)) :
    ∃ u : Input, u 0 = a ∧ u 1 = b ∧ right u = right t ∧ value x u = value x t := by
  have e : ∀ (a b : Bool) t, left t = (a ^^ b) →
      (t 0 = a ∧ t 1 = b) ∨ ((reverseAll t) 0 = a ∧ (reverseAll t) 1 = b) := by native_decide
  rcases e a b t h with m|m
  · exact ⟨t,m.1,m.2,rfl,rfl⟩
  have r : ∀ t, right (reverseAll t) = right t := by native_decide
  exact ⟨_,m.1,m.2,r t,invariant x t⟩

theorem exact_outputs (l a b y) : y ∈ outputs l (a ^^ b) ↔ Attain l a b y := by
  induction l generalizing a b y with
  | last x =>
    simp only [outputs,Attain,mem_image,choices,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨t,h,rfl⟩
      obtain ⟨u,m,n,_,e⟩ := align x a b t h
      exact ⟨u,m,n,e⟩
    rintro ⟨t,rfl,rfl,rfl⟩;exact ⟨t,rfl,rfl⟩
  | more x l ih =>
    simp only [outputs,Attain,mem_biUnion,mem_image,choices,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨t,h,z,d,rfl⟩
      obtain ⟨u,m,n,r,e⟩ := align x a b t h
      rw [← r] at d
      exact ⟨u,m,n,z,(ih _ _ _).mp d,by rw [e]⟩
    rintro ⟨t,rfl,rfl,z,d,rfl⟩;exact ⟨t,rfl,z,(ih _ _ _).mpr d,rfl⟩

theorem outputs_ne (l s) : (outputs l s).Nonempty := by
  have e : (choices s).Nonempty := ⟨fun i => if i=1 then s else false,by simp [choices,left]⟩
  induction l generalizing s with
  | last x => rw [outputs];exact e.image _
  | more x l ih =>
    obtain ⟨t,h⟩ := e
    rw [outputs]
    have a : (choices (right t)).Nonempty :=
      ⟨fun i => if i=1 then right t else false,by simp [choices,left]⟩
    obtain ⟨z,m⟩ := ih (right t) a
    exact ⟨_,mem_biUnion.mpr ⟨t,h,mem_image.mpr ⟨z,m,rfl⟩⟩⟩

def high (l s) := (outputs l s).sup' (outputs_ne l s) id
def low (l s) := (outputs l s).inf' (outputs_ne l s) id
def center (l s) := (high l s + low l s)/2
def radius (l s) := (high l s - low l s)/2
def avg (f : Bool → ℝ) := (f false + f true)/2
def tiltOf (f : Bool → ℝ) := (f false - f true)/2
theorem two_values (f s) : avg f + tiltOf f * sign s = f s := by
  cases s <;> simp [avg,tiltOf,sign,Walsh.sign] <;> ring
def Limit (l : Path) (c a p r : ℝ) :=
  ∀ s y, y ∈ outputs l s → |y + c + a*sign s| ≤ r + p*sign s

theorem summary (l) :
    Limit l (-avg (center l)) (-tiltOf (center l)) (tiltOf (radius l)) (avg (radius l)) := by
  intro s y hy
  have h : y ≤ high l s := le_sup' id hy
  have d : low l s ≤ y := inf'_le id hy
  rw [two_values]
  have z := two_values (center l) s
  unfold radius center at *
  rw [abs_le];constructor <;> linarith

theorem head_box {x l c a p r} (h : Limit (.more x l) c a p r) :
    Envelope x (c + avg (center l)) a (tiltOf (center l)) p (-tiltOf (radius l))
      (r-avg (radius l)) := by
  intro t
  have e (y) (hy : y ∈ outputs l (right t)) :=
    h (left t) (value x t+y) (by
      rw [outputs]
      exact mem_biUnion.mpr ⟨t,by simp [choices],mem_image.mpr ⟨y,hy,rfl⟩⟩)
  have u : high l (right t) ∈ outputs l (right t) := by
    obtain ⟨y,m,d⟩ := exists_mem_eq_sup' (outputs_ne l (right t)) id
    exact (show high l (right t) = y from d).symm ▸ m
  have v : low l (right t) ∈ outputs l (right t) := by
    obtain ⟨y,m,d⟩ := exists_mem_eq_inf' (outputs_ne l (right t)) id
    exact (show low l (right t) = y from d).symm ▸ m
  have m := two_values (center l) (right t)
  have d := two_values (radius l) (right t)
  unfold center at m ⊢
  unfold radius at d ⊢
  rw [abs_le]
  constructor <;> linarith only [m,d,(abs_le.mp (e _ u)).2,(abs_le.mp (e _ v)).1]
end
end OpenRecursion.Math.Move
