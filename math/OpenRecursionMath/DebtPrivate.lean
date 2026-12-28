import OpenRecursionMath.DebtCycle
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

open Walsh

/-- 2k+1 pairs. The unmatched link goes from the last uniform pair
back to the first one. No responding pair sees both ends for k ≥ 2. -/
def oddLayout (k : ℕ) (h : 2 ≤ k) : Layout (Fin k) (Fin (k+1)) where
  a := 0
  b := Fin.last k
  sep := by simp [Fin.ext_iff];omega
  left := Fin.castSucc
  right := Fin.succ
  apart := by
    intro i
    simp [Apart,Fin.ext_iff]
    omega

/-- 2k pairs. Use a dummy uniform pair and a zero unmatched link. -/
def evenLayout (k : ℕ) (h : 2 ≤ k) : Layout (Fin k) (Option (Fin k)) where
  a := some ⟨0,by omega⟩
  b := none
  sep := by simp
  left := some
  right := fun i => some (if hi : i.val+1 < k then ⟨i.val+1,hi⟩ else ⟨0,by omega⟩)
  apart := by
    intro i
    simp only [Apart,Option.some.injEq,ne_eq,reduceCtorEq]
    split <;> simp [Fin.ext_iff]; omega

/-- At fixed separator signs each private pair has two fields and one bond. -/
structure Leaf where
  l : ℝ
  r : ℝ
  edge : ℝ
def leafValue (d : Leaf) (s : Pair) := d.l*sign s.1 + d.r*sign s.2 + d.edge*prod s
theorem leaf_floor (d : Leaf) : ∃ s t, |d.edge| ≤ leafValue d s ∧ leafValue d t ≤ -|d.edge| := by
  have a (x y z : ℝ) (h : x+y = 2*z) : z ≤ x ∨ z ≤ y := by by_contra! bad;linarith
  have b (x y z : ℝ) (h : x+y = 2*z) : x ≤ z ∨ y ≤ z := by by_contra! bad;linarith
  have e : leafValue d (false,false) + leafValue d (true,true) = 2*d.edge := by
    simp [leafValue,prod,sign];ring
  have f : leafValue d (false,true) + leafValue d (true,false) = 2*(-d.edge) := by
    simp [leafValue,prod,sign];ring
  rcases le_total 0 d.edge with h|h
  · rw [abs_of_nonneg h]
    rcases a _ _ _ e with u|u <;> rcases b _ _ _ f with v|v <;> exact ⟨_,_,u,v⟩
  rw [abs_of_nonpos h,neg_neg]
  rcases a _ _ _ f with u|u <;> rcases b _ _ _ e with v|v <;> exact ⟨_,_,u,v⟩

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]
abbrev Leaves (I J K : Type) := Draw I → Draw J → K → Leaf
def Margin (l : Leaves I J K) (u v : K → ℝ) :=
  ∀ x y k, ∃ s t, u k ≤ leafValue (l x y k) s ∧ leafValue (l x y k) t ≤ -(v k)

def Box (g : Layout I J) (d : Vec) (p : I → Panel) (w : J → ℝ) (l : Leaves I J K) :=
  ∃ c : ℝ, ∀ x y (z : Draw K), |core g d p w x y + (∑ k, leafValue (l x y k) (z k)) + c| ≤ 1

theorem budget {g : Layout I J} {d p w} {l : Leaves I J K} {u v}
    (box : Box g d p w l) (m : Margin l u v) :
    bill d p ≤ 1 - ((∑ k, u k) + ∑ k, v k)/2 := by
  obtain ⟨c,h⟩ := box
  apply main_estimate g d p w
  intro x y x' y'
  choose s t hs using m x y
  choose a b ha using m x' y'
  have f := sum_le_sum (s:=univ) (fun i _ => (hs i).1)
  have j := sum_le_sum (s:=univ) (fun i _ => (ha i).2)
  rw [sum_neg_distrib] at j
  linarith only [f,j,(abs_le.mp (h x y s)).2,(abs_le.mp (h x' y' b)).1]

theorem debt {g : Layout I J} {d p w} {l : Leaves I J K} {u v M}
    (box : Box g d p w l) (m : Margin l u v) (cap : LoadCap d p M) :
    Cross d p + √(2*M)*(((∑ k, u k) + ∑ k, v k)/2) ≤ √(2*M) := by
  have e := (cost cap).trans (mul_le_mul_of_nonneg_left (budget box m) (Real.sqrt_nonneg _))
  linarith

theorem residual {g : Layout I J} {d p w} {l : Leaves I J K} {u v M V}
    (box : Box g d p w l) (m : Margin l u v) (cap : LoadCap d p M) (pos : 0 < V)
    (win : 4*M/V^2 < 16/9) :
    (3/2 - √2)*√M + √(2*M)*(((∑ k, u k) + ∑ k, v k)/2) < V - Cross d p := by
  have nn : 0 ≤ M := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans cap.1.1
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at win
  have a : 3/2*√M < V := by
    by_contra! bad
    have f := pow_le_pow_left₀ pos.le bad 2
    rw [mul_pow,Real.sq_sqrt nn] at f
    linarith
  have b := debt box m cap
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at b ⊢
  linarith

/-- Extra private bonds can be paid out of the margin. For a pure
cross ring plus disjoint private bonds, V is exactly the displayed sum. -/
theorem private_bonds {g : Layout I J} {d p w} {l : Leaves I J K} {M : ℝ} (b : K → ℝ)
    (box : Box g d p w l) (cap : LoadCap d p M)
    (fixed : ∀ x y k, (l x y k).edge = b k) (load : ∀ k, b k ^ 2 ≤ M)
    (v : 0 < Cross d p + ∑ k, b k ^ 2) :
    2 ≤ 4*M/(Cross d p + ∑ k, b k ^ 2)^2 := by
  have nn : 0 ≤ M := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans cap.1.1
  have h : Margin l (fun k => |b k|) (fun k => |b k|) := by
    intro x y k
    have e := leaf_floor (l x y k)
    rwa [fixed] at e
  have a := debt box h cap
  have r := sum_le_sum (s:=univ) fun k _ => show b k ^ 2 ≤ √(2*M)*|b k| from by
    have z : |b k| ≤ √(2*M) := Real.le_sqrt_of_sq_le (by rw [sq_abs];linarith [load k])
    rw [← sq_abs,pow_two];exact mul_le_mul_of_nonneg_right z (abs_nonneg _)
  rw [← mul_sum] at r
  have t := pow_le_pow_left₀ v.le (show Cross d p + ∑ k, b k ^ 2 ≤ √(2*M) by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at t
  rw [le_div_iff₀ (by positivity)];linarith

#print axioms private_bonds
#print axioms debt
#print axioms residual
end
end OpenRecursion.Math.Debt
