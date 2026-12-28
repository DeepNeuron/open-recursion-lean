import OpenRecursionMath.SixOrbit
namespace OpenRecursion.Math.Six
open Finset

def loadZ (v : Z) (i : Site) := ∑ j, if inc i j then v j ^ 2 else 0
def fee (s : Seed) (i : Site) : ℤ := (Nat.sqrt (1000000 * (loadZ (seed s) i).toNat) : ℤ) + 1

theorem budgets : ∀ s : Seed, s ≠ 11 →
    (∑ i, fee s i) ≤ 2380000 ∧ ∀ i, 0 ≤ fee s i ∧ 1000000 * loadZ (seed s) i ≤ fee s i ^ 2 := by
  native_decide

noncomputable section
def mass (x : X) (i : Site) := ∑ j, if inc i j then x j ^ 2 else 0
def L (x : X) := ∑ i, √(mass x i)
def V (x : X) := ip x x - x 15 ^ 2
def Tight (x : X) := ∃ v, Orbit 11 v ∧ x = point v

theorem mass_nn (x : X) (i : Site) : 0 ≤ mass x i := by
  apply sum_nonneg; intro j _; split <;> positivity

theorem L_nn (x : X) : 0 ≤ L x := sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem ite_castNat (p : Prop) [Decidable p] (a b : ℕ) : ((if p then a else b : ℕ) : ℝ) = (if p then (a:ℝ) else b) := by split <;> rfl

theorem total (x : X) : ∑ i, mass x i = 2 * V x := by
  have c : ∀ j : Col, (∑ i, if inc i j then 1 else 0 : ℕ) = if j = 15 then 0 else 2 := by
    native_decide
  have col (j : Col) : (∑ i, if inc i j then x j ^ 2 else 0) =
      2 * (x j * x j - if j = 15 then x j ^ 2 else 0) := by
    have h := congrArg (Nat.cast (R := ℝ)) (c j)
    simp only [Nat.cast_sum, ite_castNat, Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
    have t := congrArg (fun z => z * x j ^ 2) h
    simp only [sum_mul,ite_mul,zero_mul,one_mul] at t
    rw [t]; split <;> ring
  unfold mass
  rw [sum_comm]
  simp_rw [col]
  simp [V,ip,← mul_sum,sum_sub_distrib]

theorem sum_div {α : Type} [Fintype α] (f : α → ℝ) (a : ℝ) : (∑ i, f i) / a = ∑ i, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

theorem mass_point (v : Z) (i : Site) : mass (point v) i = (loadZ v i : ℝ) / 840^2 := by
  simp only [mass,point,Pi.smul_apply,smul_eq_mul,liftZ,loadZ,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  split <;> push_cast <;> ring

theorem ip_point (v w : Z) : ip (point v) (point w) = (dot v w : ℝ) / 840^2 := by
  rw [point,point,ip_mul,ip_symm,ip_mul,ip_symm,dot_cast]; ring

theorem mass_move (g : Move) (x : X) (i : Site) :
    mass (turn g x) (siteMap g i) = mass x i := by
  symm
  apply Fintype.sum_equiv (perm g)
  intro j
  simp only [perm,Equiv.coe_fn_mk,(sites g i).2 j,turn,(basic g j).1]
  split <;> simp

theorem L_move (g : Move) (x : X) : L (turn g x) = L x := by
  symm
  apply Fintype.sum_equiv (sitePerm g)
  intro i
  rw [show sitePerm g i = siteMap g i from rfl,mass_move]

theorem norm_bound {s v} (h : Orbit s v) : ip (point v) (point v) ≤ 1 := by
  induction h with
  | root =>
    have z : ∀ s, dot (seed s) (seed s) ≤ 840^2 := by native_decide
    rw [ip_point,div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast z s
  | act _ g ih => rwa [point_step,ip_turn]

theorem gap {s v} (h : Orbit s v) (hs : s ≠ 11) : L (point v) ≤ 17/6 := by
  induction h with
  | root =>
    apply le_trans (b := ∑ i, (fee s i : ℝ) / 840000)
    · apply sum_le_sum
      intro i _
      obtain ⟨a,b⟩ := (budgets s hs).2 i
      rw [mass_point,Real.sqrt_le_iff]
      constructor
      · exact div_nonneg (by exact_mod_cast a) (by norm_num)
      · have e : 1000000 * (loadZ (seed s) i : ℝ) ≤ (fee s i : ℝ)^2 := by exact_mod_cast b
        linarith
    · rw [← sum_div,← Int.cast_sum]
      have e : (↑(∑ i, fee s i) : ℝ) ≤ 2380000 := by exact_mod_cast (budgets s hs).1
      linarith
  | act _ g ih => rwa [point_step,L_move]

theorem tri {v} (h : Orbit 11 v) :
    ip (point v) (point v) = 3/4 ∧ (point v) 15 = 0 ∧ ∀ i, mass (point v) i = 1/4 := by
  induction h with
  | root =>
    have a : dot (seed 11) (seed 11) = 529200 := by native_decide
    have b : seed 11 15 = 0 := by native_decide
    have c : ∀ i, loadZ (seed 11) i = 176400 := by native_decide
    rw [ip_point,a]
    refine ⟨by norm_num, by simp [point,liftZ,b], fun i => ?_⟩
    rw [mass_point,c]; norm_num
  | @act v h g ih =>
    rw [point_step,ip_turn]
    have fix : ∀ g, src g 15 = 15 := by native_decide
    refine ⟨ih.1, by simp [turn,fix,ih.2.1], fun i => ?_⟩
    simpa only [(sites g i).1] using (mass_move g (point v) (siteMap g i)).trans (ih.2.2 _)

theorem tri_L {v} (h : Orbit 11 v) : L (point v) = 3 := by
  have e : √(1/4:ℝ) = 1/2 := by
    rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [L,(tri h).2.2,e,Site]

theorem limit_known {v} (h : Known v) : L (point v) ≤ 3 := by
  obtain ⟨s,h⟩ := h
  by_cases e : s = 11
  · subst s; exact (tri_L h).le
  exact (gap h e).trans (by norm_num)

end
end OpenRecursion.Math.Six
