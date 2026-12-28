import OpenRecursionMath.DebtFields
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- Alternate pairs respond to two neighboring uniform pairs. For odd
cycles a and b are the endpoints of the one remaining link. -/
structure Layout (I J : Type) where
  a : J
  b : J
  sep : a ≠ b
  left : I → J
  right : I → J
  apart : ∀ i, Apart a b (left i) (right i)

def core (g : Layout I J) (d : Vec) (p : I → Panel) (w : J → ℝ)
    (x : Draw I) (y : Draw J) :=
  link d (y g.a) (y g.b) + (∑ j, w j * prod (y j)) +
    ∑ i, gain (p i) (x i) (y (g.left i)) (y (g.right i))

def response (g : Layout I J) (p : I → Panel) (y : Draw J) (i : I) :=
  choose (p i) (y (g.left i)) (y (g.right i))

def high (g : Layout I J) (p : I → Panel) (u : Pair ≃ Pair) (z : Draw J) :=
  response g p (tie g.a g.b u z)
def low (g : Layout I J) (p : I → Panel) (v : Pair ≃ Pair) (z : Draw J) :=
  fun i => opposite (high g p v z i)

def Cross (d : Vec) (p : I → Panel) := mass d + ∑ i, power (p i)
def bill (d : Vec) (p : I → Panel) := dist d + ∑ i, price (p i)

theorem main_estimate (g : Layout I J) (d : Vec) (p : I → Panel) (w : J → ℝ) {R : ℝ}
    (box : ∀ x y x' y', core g d p w x y - core g d p w x' y' ≤ 2*R) :
    bill d p ≤ R := by
  obtain ⟨u,v,rev,hu,hv⟩ := signed_law d
  let U := tie g.a g.b u
  let V := tie g.a g.b v
  have same (z : Draw J) (j) : prod (U z j) = prod (V z j) := by
    unfold U V tie
    split
    · rw [rev]
      have e : ∀ a : Pair, prod a = prod (!a.1,!a.2) := by
        rintro ⟨a,b⟩;cases a <;> cases b <;> norm_num [prod,Walsh.sign]
      exact e _
    rfl
  let localDiff := fun i z => take (p i) (U z (g.left i)) (U z (g.right i)) -
    give (p i) (V z (g.left i)) (V z (g.right i))
  have avgDiff (i) : E (localDiff i) = 2*price (p i) := by
    unfold localDiff U V
    rw [subE,local_law (g.apart i) u (take (p i)),local_law (g.apart i) v (give (p i))]
    exact payoff _
  have step (z : Draw J) :
      (link d (z g.a) (u (z g.a)) - link d (z g.a) (v (z g.a))) + ∑ i, localDiff i z ≤ 2*R := by
    have e := box (high g p u z) (U z) (low g p v z) (V z)
    simp only [core,same z,high,low,response,take,give,localDiff,sum_sub_distrib] at e ⊢
    simp only [U,V,tie,if_neg g.sep,if_true] at e ⊢
    linarith only [e]
  have a := leE step
  rw [addE,subE,single g.a (fun s => link d s (u s)),single g.a (fun s => link d s (v s)),hu,hv,
    sumE localDiff] at a
  simp only [avgDiff,← mul_sum] at a
  unfold bill
  linarith only [a]

def LoadCap (d : Vec) (p : I → Panel) (M : ℝ) :=
  Cap d M ∧ ∀ i, mass (p i).first ≤ M ∧ mass (p i).second ≤ M

theorem cost {d : Vec} {p : I → Panel} {M : ℝ} (cap : LoadCap d p M) :
    Cross d p ≤ √(2*M)*bill d p := by
  have t := sum_le_sum (s:=univ) (fun i _ => panel_cost (cap.2 i))
  rw [← mul_sum] at t
  rw [bill,mul_add]
  exact add_le_add (link_cost cap.1) t

theorem cross_floor (g : Layout I J) (d : Vec) (p : I → Panel) (w : J → ℝ) {M}
    (box : ∀ x y x' y', core g d p w x y - core g d p w x' y' ≤ 2*1)
    (cap : LoadCap d p M) (v : 0 < Cross d p) : 2 ≤ 4*M/(Cross d p)^2 := by
  have h := (cost cap).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (main_estimate g d p w box))
  have m : 0 ≤ M := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans cap.1.1
  have u := pow_le_pow_left₀ v.le h 2
  rw [Real.sq_sqrt (by positivity)] at u
  rw [le_div_iff₀ (by positivity)];linarith

#print axioms cross_floor
end
end OpenRecursion.Math.Debt
