import OpenRecursionMath.GlueLocal
import OpenRecursionMath.GluePair

namespace OpenRecursion.Math.Glue
open Finset
noncomputable section

theorem wire_split (z : X) : spoke z 0 + spoke z 1 = U z := by
  have e : ∀ j, (fan 0 j || fan 1 j) = wire j ∧ (fan 0 j && fan 1 j) = false := by native_decide
  unfold spoke U square
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [← (e j).1]
  have h := (e j).2
  cases a : fan 0 j <;> cases b : fan 1 j <;> simp [a,b] at h ⊢

theorem two (f : Port → ℝ) : (∑ k, f k) = f 0 + f 1 := by
  rw [show (univ : Finset Port) = {0,1} by native_decide,sum_insert (by decide),sum_singleton]

theorem pair_ports (x y : X) {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    (∑ k, √(((q • x) 0 + (p • y) 0)^2 + (spoke (q • x) k + spoke (p • y) k))) ≤
      √(mix x y q p) := by
  let r (k) := ((q • x) 0 + (p • y) 0)^2 + (spoke (q • x) k + spoke (p • y) k)
  have pos (k) : 0 ≤ r k := add_nonneg (sq_nonneg _) (add_nonneg (square_nn _ _) (square_nn _ _))
  have l : (√(r 0) + √(r 1))^2 ≤ 2 * (r 0 + r 1) := by
    nlinarith [sq_nonneg (√(r 0) - √(r 1)),Real.sq_sqrt (pos 0),Real.sq_sqrt (pos 1)]
  have d : ((q • x) 0 + (p • y) 0)^2 ≤ (q * D x + p * D y)^2 := by
    rw [sq_le_sq]
    apply le_trans (abs_add_le _ _)
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq,D]
    exact le_abs_self _
  have z : 2 * (r 0 + r 1) ≤ mix x y q p := by
    unfold r mix
    rw [← wire_split x,← wire_split y]
    simp only [spoke,scale_sq]
    linarith
  rw [two]
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt ((by have := pos 0; have := pos 1; linarith [pos 0] :
    0 ≤ 2 * (r 0 + r 1)).trans z)]; exact l.trans z) (Real.sqrt_nonneg _)

variable {I : Type} [Fintype I] [DecidableEq I]
def atSite (i : I) (z : X) : I → X := fun a => if a = i then z else 0

theorem alone {b : I → X} (h : ∀ y, eval b y ≤ L y) (i : I) (z : X) :
    ip (b i) z ≤ localL z := by
  have t := h (atSite i z)
  have aux (f : X → ℝ) (e : f 0 = 0) : (∑ a, f (atSite i z a)) = f z := by
    simp [atSite,apply_ite f,e]
  have m (k) := aux (fun w => spoke w k) (by simp [spoke,square])
  have n := aux P (by simp [P,square])
  have d := aux (fun w => w 0) rfl
  have a : eval b (atSite i z) = ip (b i) z := by
    unfold eval
    rw [sum_eq_single i]
    · simp [atSite]
    · intro j _ ne; simp [atSite,ne,ip]
    · simp
  rw [a,L,n] at t
  simp only [common,d,m] at t
  exact t

theorem apart {b : I → X} (h : ∀ y, eval b y ≤ L y) {i j : I} (ne : i ≠ j) (x y : X) :
    ip (b i) x + ip (b j) y ≤ P x + P y +
      ∑ k, √((x 0 + y 0)^2 + (spoke x k + spoke y k)) := by
  let z := atSite i x + atSite j y
  have zi : z i = x := by simp [z,atSite,ne]
  have zj : z j = y := by simp [z,atSite,ne.symm]
  have aux (f : I → X → ℝ) (e : ∀ a, f a 0 = 0) :
      (∑ a, f a (z a)) = f i x + f j y := by
    have t (a : I) : f a (z a) = (if a = i then f i x else 0) + (if a = j then f j y else 0) := by
      by_cases h1 : a = i
      · subst a; simp [zi,ne]
      by_cases h2 : a = j
      · subst a; simp [zj,ne.symm]
      simp [z,atSite,h1,h2,e]
    simp_rw [t]
    simp [sum_add_distrib]
  have a := h z
  have m (k) := aux (fun _ w => spoke w k) (by simp [spoke,square])
  have n := aux (fun _ => P) (by simp [P,square])
  have d := aux (fun _ w => w 0) (fun _ => rfl)
  have l := aux (fun a => ip (b a)) (by simp [ip])
  simpa only [eval,L,common,d,m,n,l] using a

end
end OpenRecursion.Math.Glue
