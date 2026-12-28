import OpenRecursionMath.LoopPage
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section
abbrev State := Bool × Bool
def incoming (t : Input) : State := (t 0,t 1)
def outgoing (t : Input) : State := (t 2,t 3)
def put (t : Input) (z : State) : Input :=
  fun i => if i=0 then z.1 else if i=1 then z.2 else t i
def rev (t : Input) := put t (!(t 0),!(t 1))
def osc (x : X) := univ.sup' (show (univ : Finset Input).Nonempty from univ_nonempty)
  (fun t => |value x t - value x (rev t)|)
theorem variation (x t) : |value x t - value x (rev t)| ≤ osc x := le_sup' (fun u => |value x u - value x (rev u)|) (mem_univ t)
theorem osc_nn (x) : 0 ≤ osc x := (abs_nonneg _).trans (variation x (fun _ => false))
theorem repair {x : X} (hx : x 0 = 0) (t z) : value x t ≤ value x (put t z) + osc x ∧
    value x (put t z) ≤ value x t + osc x := by
  let u := put t z
  have same : ∀ (t : Input) (z : State) (j : Six.Col), j ≠ 0 →
      Six.row t false j + Six.row (rev t) false j =
        Six.row (put t z) false j + Six.row (rev (put t z)) false j := by native_decide
  have e (a) : value x a = Six.ip (Six.liftZ (Six.row a false)) (project x) := by
    rw [Six.eval_row,show Walsh.sign false = 1 by rfl,one_mul]; rfl
  have m : value x t + value x (rev t) = value x u + value x (rev u) := by
    simp only [e,Six.ip,← sum_add_distrib]
    apply sum_congr rfl;intro j _
    by_cases h : j = 0
    · subst j; rw [show project x 0 = 0 from hx];simp
    rw [← add_mul,← add_mul]
    have a := congrArg (fun k : ℤ => (k:ℝ)) (same t z j h)
    dsimp only at a;push_cast at a
    exact congrArg (fun k => k*project x j) a
  change value x t ≤ value x u + _ ∧ value x u ≤ value x t + _
  have h := abs_le.mp (variation x t)
  have j := abs_le.mp (variation x u)
  constructor <;> linarith

theorem allowance {x c a b p q r} (h : Envelope x c a b p q r) : osc x ≤ 4*r := by
  apply sup'_le
  intro t _
  have all (s d : Bool) : 0 ≤ r+p*sign s+q*sign d := by
    let u := (![false,s,false,d,false,false] : Input)
    have e : left u = s := by cases s <;> rfl
    have f : right u = d := by cases d <;> rfl
    have a := (abs_nonneg _).trans (h u)
    rwa [e,f] at a
  have l := all (!(left t)) (!(right t))
  have flip (b) : sign (!b) = -sign b := by cases b <;> simp [sign,Walsh.sign]
  rw [flip,flip] at l
  have y := abs_le.mp (h t)
  have z := abs_le.mp (h (rev t))
  have o : ∀ t, left (rev t) = left t ∧ right (rev t) = right t := by native_decide
  rw [(o t).1,(o t).2] at z
  rw [abs_le];constructor <;> linarith

def walk : List X → State → State → ℝ → Prop
  | [],a,b,v => a=b ∧ v=0
  | x::xs,a,b,v => ∃ t, incoming t = a ∧ ∃ u, walk xs (outgoing t) b u ∧ value x t + u = v
def ClosedRing (xs : List X) := ∀ a v, walk xs a a v → |v| ≤ 1
def OpenAt (xs : List X) (r : ℝ) := ∀ a b v, walk xs a b v → |v| ≤ r

theorem cut_cost {x xs} (h : ClosedRing (x::xs)) (hz : x 0 = 0) :
    OpenAt (x::xs) (1+osc x) := by
  intro a b v hv
  rw [walk] at hv
  obtain ⟨t,_,u,d,rfl⟩ := hv
  have p : ∀ t z, incoming (put t z) = z ∧ outgoing (put t z) = outgoing t := by native_decide
  have g := abs_le.mp (h b (value x (put t b)+u) (by
    rw [walk]
    exact ⟨_,(p t b).1,u,by rwa [(p t b).2],rfl⟩))
  have e := repair hz t b
  rw [abs_le]; constructor <;> linarith

theorem walk_sum (xs ys a b v) : walk (xs++ys) a b v ↔
    ∃ c m n, walk xs a c m ∧ walk ys c b n ∧ m+n=v := by
  induction xs generalizing a v with
  | nil =>
    simp [walk]
  | cons x xs ih =>
    rw [List.cons_append,walk]
    constructor
    · rintro ⟨t,d,u,h,rfl⟩
      obtain ⟨c,m,n,i,j,rfl⟩ := (ih _ _).mp h
      exact ⟨c,_,n,by rw [walk];exact ⟨t,d,m,i,rfl⟩,j,add_assoc _ _ _⟩
    rintro ⟨c,m,n,i,j,rfl⟩
    rw [walk] at i
    obtain ⟨t,d,l,p,rfl⟩ := i
    exact ⟨t,d,l+n,(ih _ _).mpr ⟨c,l,n,p,j,rfl⟩,(add_assoc _ _ _).symm⟩

theorem reroot {xs ys} (h : ClosedRing (xs++ys)) : ClosedRing (ys++xs) := by
  intro a v hv
  obtain ⟨c,m,n,i,j,rfl⟩ := (walk_sum _ _ _ _ _).mp hv
  exact h c _ ((walk_sum _ _ _ _ _).mpr ⟨a,n,m,j,i,add_comm _ _⟩)
end
end OpenRecursion.Math.Loop
