import OpenRecursionMath.DebtLink
namespace OpenRecursion.Math.Debt
open Finset Interference
noncomputable section

open Walsh

def field (c : Vec) (s t : Pair) :=
  (c 0 * sign s.1 + c 1 * sign s.2) + (c 2 * sign t.1 + c 3 * sign t.2)

theorem field_mean (c : Vec) :
    E (fun s => E (fun t => |field c s t|)) = avg c := by
  have inner (x : ℝ) :
      E (fun t : Pair => |x + (c 2 * sign t.1 + c 3 * sign t.2)|) =
        (max |x| |c 2+c 3| + max |x| |c 2-c 3|)/2 := by
    norm_num [E,Pair,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,sign]
    have u := pm x (c 2+c 3)
    have v := pm x (c 2-c 3)
    simp only [sub_eq_add_neg,neg_add,neg_neg] at u v ⊢
    linarith only [u,v]
  simp only [field,inner]
  norm_num [E,Pair,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,sign,avg]
  rw [show -c 0 + -c 1 = -(c 0+c 1) by ring,show -c 0+c 1 = -(c 0-c 1) by ring,
    abs_neg,abs_neg,← sub_eq_add_neg]
  ring

structure Panel where
  first : Vec
  second : Vec
  bond : ℝ

def prod (x : Pair) := sign x.1 * sign x.2
def choose (p : Panel) (s t : Pair) : Pair := (adapt (field p.first s t),adapt (field p.second s t))
def opposite (x : Pair) : Pair := (!x.1,!x.2)
def gain (p : Panel) (x s t : Pair) :=
  field p.first s t * sign x.1 + field p.second s t * sign x.2 + p.bond * prod x

def take (p : Panel) (s t : Pair) := gain p (choose p s t) s t
def give (p : Panel) (s t : Pair) := gain p (opposite (choose p s t)) s t
def price (p : Panel) := avg p.first + avg p.second
def power (p : Panel) := mass p.first + mass p.second

theorem payoff (p : Panel) : E (fun s => E (take p s)) - E (fun s => E (give p s)) =
    2 * price p := by
  have neg (x) : sign (!x) = -sign x := by cases x <;> simp [sign]
  have e (s t) : take p s t - give p s t = (|field p.first s t| + |field p.second s t|) +
      (|field p.first s t| + |field p.second s t|) := by
    simp only [take,give,gain,choose,opposite,prod,neg,mul_neg,neg_mul_neg,adapted];ring
  rw [← subE]
  simp only [← subE (take p _) (give p _),e]
  simp only [addE,field_mean,price];ring

theorem row_cost {c M} (h : mass c ≤ M) :
    mass c ≤ √(2*M) * avg c := by
  have n : 0 ≤ mass c := sum_nonneg fun _ _ => sq_nonneg _
  have m : 0 ≤ M := n.trans h
  have f : 0 ≤ avg c := by
    rw [← field_mean]
    unfold E
    exact div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
      abs_nonneg _) (by positivity)) (by positivity)
  have q := mul_le_mul h (khintchine_four c) n m
  have k := Real.sq_sqrt (show 0 ≤ 2*M by positivity)
  have r : (mass c)^2 ≤ (√(2*M)*avg c)^2 := by rw [mul_pow,k];linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2*M)) f]

theorem panel_cost {p : Panel} {M} (h : mass p.first ≤ M ∧ mass p.second ≤ M) :
    power p ≤ √(2*M) * price p := by
  unfold power price
  rw [mul_add]
  exact add_le_add (row_cost h.1) (row_cost h.2)
end
end OpenRecursion.Math.Debt
