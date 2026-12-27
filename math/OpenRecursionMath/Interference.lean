import OpenRecursionMath.Triangle
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed channels on three sign pairs. The eight channel settings form
a cube. A term is an edge: it ignores exactly one of the three selectors.
The two endpoints therefore see the same coefficient. -/
namespace OpenRecursion.Math.Interference
open Finset
noncomputable section

abbrev Row := Fin 4
abbrev Axis := Fin 3

/-- Even selector settings index the rows. The odd columns are numbered
by their antipodes. Each missing site gives a different perfect matching. -/
def partner (i : Row) (k : Axis) : Row :=
  match k, i with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 3
  | 0, 3 => 2
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 0
  | 1, 3 => 1
  | 2, 0 => 3
  | 2, 1 => 2
  | 2, 2 => 1
  | 2, 3 => 0

lemma partner_twice : ∀ i k, partner (partner i k) k = i := by decide

private lemma three (f : Axis → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset Axis) = {0,1,2} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

private lemma four (f : Row → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (univ : Finset Row) = {0,1,2,3} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

/-- A perfect matching of the three-cube omits one direction. The finite
check involves only the 3^4 ways to choose one direction per row. -/
theorem missing (g : Row → Axis) (inj : Function.Injective (fun i => partner i (g i))) :
    ∃ k : Axis, ∀ i, g i ≠ k := by
  have tab : ∀ a b c d : Axis,
      partner 0 a ≠ partner 1 b → partner 0 a ≠ partner 2 c →
      partner 0 a ≠ partner 3 d → partner 1 b ≠ partner 2 c →
      partner 1 b ≠ partner 3 d → partner 2 c ≠ partner 3 d →
      ∃ k : Axis, a ≠ k ∧ b ≠ k ∧ c ≠ k ∧ d ≠ k := by decide
  obtain ⟨k,a,b,c,d⟩ := tab (g 0) (g 1) (g 2) (g 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨k, ?_⟩
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

private lemma two_entries {α : Type} [DecidableEq α] [Fintype α] (f : α → ℝ)
    (nn : ∀ i, 0 ≤ f i) {i j : α} (ne : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  rw [← sum_pair (f := f) ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => nn a

private lemma collision (f : Row → ℝ) (cap : ∀ i, f i ≤ 1) {i j : Row}
    (ne : i ≠ j) (pair : f i + f j ≤ 1) : ∑ k, f k ≤ 3 := by
  have t := two_entries (fun k => 1 - f k) (fun k => sub_nonneg.mpr (cap k)) ne
  rw [sum_sub_distrib, four (fun _ => 1)] at t
  dsimp only at t
  linarith

variable (a : Row → Axis → ℝ)

def energy := ∑ i, ∑ k, (a i k)^2
def omitted (k : Axis) := ∑ i, (a i k)^2

/-- At high energy the row maximizers cannot collide, so the unused
direction can carry only the unspent row mass. -/
theorem concentration
    (rows : ∀ i, ∑ k, |a i k| ≤ 1)
    (cols : ∀ j, ∑ k, |a (partner j k) k| ≤ 1)
    (high : 3 < energy a) : ∃ k, omitted a k ≤ 4 - energy a := by
  have pick (i : Row) : ∃ k, ∀ l, |a i l| ≤ |a i k| := by
    obtain ⟨k,_,h⟩ := exists_max_image univ (fun k => |a i k|) univ_nonempty
    exact ⟨k,fun l => h l (mem_univ l)⟩
  choose g hg using pick
  let f := fun i => |a i (g i)|
  have cap (i : Row) : f i ≤ 1 :=
    (single_le_sum (f := fun k => |a i k|) (fun _ _ => abs_nonneg _) (mem_univ (g i))).trans (rows i)
  have bound (i : Row) : ∑ k, (a i k)^2 ≤ f i := by
    calc
      _ ≤ ∑ k, f i * |a i k| := by
        refine sum_le_sum fun k _ => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hg i k) (abs_nonneg _)
      _ ≤ f i := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (abs_nonneg _) (rows i)
  have big : energy a ≤ ∑ i, f i := sum_le_sum fun i _ => bound i
  have inj : Function.Injective (fun i => partner i (g i)) := by
    intro i j eq
    change partner i (g i) = partner j (g j) at eq
    by_contra ne
    have ei : partner (partner i (g i)) (g i) = i := partner_twice _ _
    have ej : partner (partner i (g i)) (g j) = j := by rw [eq, partner_twice]
    have ng : g i ≠ g j := by
      intro e
      rw [e] at ei ej
      exact ne (ei.symm.trans ej)
    have h := (two_entries (fun k => |a (partner (partner i (g i)) k) k|) (fun _ => abs_nonneg _)
      ng).trans (cols (partner i (g i)))
    rw [ei, ej] at h
    exact (not_lt_of_ge (collision f cap ne h)) (high.trans_le big)
  obtain ⟨k,hk⟩ := missing g inj
  refine ⟨k, ?_⟩
  have small (i : Row) : (a i k)^2 ≤ 1 - f i := by
    have h := (two_entries (fun l => |a i l|) (fun _ => abs_nonneg _) (hk i)).trans (rows i)
    have le : |a i k| ≤ 1 := (hg i k).trans (cap i)
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) le).trans (by unfold f; linarith)
  have hs := sum_le_sum (s := univ) (fun i _ => small i)
  rw [sum_sub_distrib, four (fun _ => 1)] at hs
  unfold omitted
  linarith

/-- Certificate at degree two. The two bit influences at site k sum
to (energy - omitted k)/4. M is an upper bound on each individual bit. -/
theorem barrier (rows : ∀ i, ∑ k, |a i k| ≤ 1)
    (cols : ∀ j, ∑ k, |a (partner j k) k| ≤ 1)
    (M : ℝ) (cap : ∀ k, energy a - omitted a k ≤ 8*M)
    (pos : 0 < energy a) : 16/9 ≤ 4*M / (energy a / 4)^2 := by
  apply (le_div_iff₀ (pow_pos (div_pos pos (by norm_num)) 2)).mpr
  by_cases hi : 3 < energy a
  · obtain ⟨k,h⟩ := concentration a rows cols hi
    have nn : 0 ≤ omitted a k := sum_nonneg fun _ _ => sq_nonneg _
    have u : 0 ≤ 6 - energy a := by linarith
    linarith [cap k, mul_nonneg (sub_nonneg.mpr hi.le) u]
  · have total : ∑ k, omitted a k = energy a := by unfold omitted energy; rw [sum_comm]
    rw [three] at total
    linarith [cap 0, cap 1, cap 2, mul_nonneg pos.le (sub_nonneg.mpr (le_of_not_gt hi))]


/-! Connect the certificate to all twelve real cross-pair coefficients. -/

open Walsh Coherence
abbrev Coeff := Fin 12 → ℝ
def value (c : Coeff) := synth (fun k => chi (Triangle.pair k)) c

private lemma distinct : Function.Injective Triangle.pair :=
  fun i j => (show ∀ i j, Triangle.pair i = Triangle.pair j → i = j by decide) i j

private lemma nonempty (i : Fin 12) : (Triangle.pair i).Nonempty := by
  rw [← card_pos]
  exact (show ∀ i, 0 < (Triangle.pair i).card by decide) i

private lemma twelve (f : Fin 12 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
      f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show (univ : Finset (Fin 12)) = {0,1,2,3,4,5,6,7,8,9,10,11} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]
  ring

/-- Conditional interaction on the two pairs other than the specified axis. -/
def edge (c : Coeff) (u v w : ℝ) : Axis → ℝ
  | 0 => c 4 + c 5*w + c 6*v + c 7*v*w
  | 1 => c 8 + c 9*u + c 10*w + c 11*w*u
  | 2 => c 0 + c 1*v + c 2*u + c 3*u*v

def table (c : Coeff) : Row → Axis → ℝ
  | 0 => edge c 1 1 1
  | 1 => edge c 1 (-1) (-1)
  | 2 => edge c (-1) 1 (-1)
  | 3 => edge c (-1) (-1) 1

def input (u v w x y z : Bool) : Cube (Fin 6)
  | 0 => x
  | 1 => xor x u
  | 2 => y
  | 3 => xor y v
  | 4 => z
  | 5 => xor z w

lemma eval (c : Coeff) (u v w x y z : Bool) :
    value c (input u v w x y z) =
    let b := edge c (sign u) (sign v) (sign w)
    b 0 * sign y * sign z + b 1 * sign z * sign x + b 2 * sign x * sign y := by
  have sx (i j : Bool) : sign (xor i j) = sign i * sign j := by
    cases i <;> cases j <;> norm_num [sign]
  rw [value, synth, twelve]
  simp (disch := decide) [chi, Triangle.pair, prod_pair, edge, input, sx]
  ring

/-- The four choices of products, together with absolute value, realize
all eight sign patterns. There is no hidden cancellation on three sites. -/
theorem budget (c : Coeff) (box : ∀ x, |value c x| ≤ 1) (u v w : Bool) :
    ∑ k, |edge c (sign u) (sign v) (sign w) k| ≤ 1 := by
  let b := edge c (sign u) (sign v) (sign w)
  have h (x y z : Bool) :
      |b 0 * sign y * sign z + b 1 * sign z * sign x + b 2 * sign x * sign y| ≤ 1 := by
    simpa only [eval] using box (input u v w x y z)
  have h0 := abs_le.mp (h false false false)
  have h1 := abs_le.mp (h true false false)
  have h2 := abs_le.mp (h false true false)
  have h3 := abs_le.mp (h false false true)
  simp only [show sign false = 1 by rfl, show sign true = -1 by rfl] at h0 h1 h2 h3
  rw [three]
  change |b 0| + |b 1| + |b 2| ≤ 1
  rcases le_total 0 (b 0) with e | e <;>
    rcases le_total 0 (b 1) with f | f <;>
    rcases le_total 0 (b 2) with g | g <;>
    simp only [abs_of_nonneg, abs_of_nonpos, e,f,g] <;> linarith

lemma row_budget (c : Coeff) (box : ∀ x, |value c x| ≤ 1) (i : Row) :
    ∑ k, |table c i k| ≤ 1 := by
  fin_cases i
  · exact budget c box false false false
  · exact budget c box false true true
  · exact budget c box true false true
  · exact budget c box true true false

lemma col_budget (c : Coeff) (box : ∀ x, |value c x| ≤ 1) (i : Row) :
    ∑ k, |table c (partner i k) k| ≤ 1 := by
  rw [three]
  have h (x y z : Bool) := budget c box x y z
  simp only [three] at h
  fin_cases i
  · exact h true true true
  · exact h true false false
  · exact h false true false
  · exact h false false true

lemma variance_formula (c : Coeff) : variance (value c) = energy (table c) / 4 := by
  rw [value, variance_synth _ distinct nonempty, twelve]
  simp only [energy, four, three, table, edge]
  ring

def peak (c : Coeff) := univ.sup' ⟨(0 : Fin 6), mem_univ _⟩ (influence (value c))

private lemma sum_load (c : Coeff) (k : Axis) :
    energy (table c) - omitted (table c) k ≤ 8 * peak c := by
  have pair (i j : Fin 6) : influence (value c) i + influence (value c) j ≤
      2 * peak c := by
    rw [two_mul]
    exact add_le_add (le_sup' _ (mem_univ i)) (le_sup' _ (mem_univ j))
  have e0 := pair 0 1
  have e1 := pair 2 3
  have e2 := pair 4 5
  simp only [value, influence_synth _ distinct, twelve] at e0 e1 e2
  simp +decide [Triangle.pair] at e0 e1 e2
  fin_cases k <;> simp [energy, omitted, three, four, table, edge] <;> linarith

theorem six_bit_bound (c : Coeff) (box : ∀ x, |value c x| ≤ 1)
    (hv : 0 < variance (value c)) :
    16/9 ≤ 4 * peak c / (variance (value c))^2 := by
  rw [variance_formula] at hv ⊢
  exact barrier _ (row_budget c box) (col_budget c box) _ (sum_load c) (by linarith)


/-! A four-cycle of sites is bipartite. In physical coordinates its two
sides have four signs each. Only one side needs the dimension bound. -/

private lemma largest (p q r s : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (pr : r ≤ p) (ps : s ≤ p) :
    4 * (p^2+q^2+r^2+s^2) ≤ (max p r + max p s + max q r + max q s)^2 := by
  rw [max_eq_left pr, max_eq_left ps]
  have h (x : ℝ) (hx : 0 ≤ x) (le : x ≤ p) : x^2 ≤ p * max q x := by
    rw [sq]
    exact mul_le_mul le (le_max_right _ _) hx (hx.trans le)
  have t : 2*q ≤ max q r + max q s := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  linarith only [h r hr pr, h s hs ps, pow_le_pow_left₀ (by linarith : 0 ≤ 2*q) t 2]

private lemma maxima (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    4 * (p^2+q^2+r^2+s^2) ≤ (max p r + max p s + max q r + max q s)^2 := by
  rcases le_total (max r s) (max p q) with h | h
  · rcases le_total q p with e | e
    · rw [max_eq_left e, max_le_iff] at h
      exact largest p q r s hq hr hs h.1 h.2
    · rw [max_eq_right e, max_le_iff] at h
      linarith only [largest q p r s hp hr hs h.1 h.2]
  · rw [max_comm p r, max_comm p s, max_comm q r, max_comm q s]
    rcases le_total s r with e | e
    · rw [max_eq_left e, max_le_iff] at h
      linarith only [largest r s p q hs hp hq h.1 h.2]
    · rw [max_eq_right e, max_le_iff] at h
      linarith only [largest s r p q hr hp hq h.1 h.2]

private lemma pm (x y : ℝ) : |x+y| + |x-y| = 2 * max |x| |y| := by
  rcases le_total |y| |x| with e | e
  · rw [max_eq_left e]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_le] at e
      rw [abs_of_nonneg (by linarith : 0 ≤ x+y), abs_of_nonneg (by linarith : 0 ≤ x-y),
        abs_of_nonneg h]; ring
    · rw [abs_of_nonpos h, abs_le] at e
      rw [abs_of_nonpos (by linarith : x+y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0),
        abs_of_nonpos h]; ring
  · rw [max_eq_right e]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, abs_le] at e
      rw [abs_of_nonneg (by linarith : 0 ≤ x+y), abs_of_nonpos (by linarith : x-y ≤ 0),
        abs_of_nonneg h]; ring
    · rw [abs_of_nonpos h, abs_le] at e
      rw [abs_of_nonpos (by linarith : x+y ≤ 0), abs_of_nonneg (by linarith : 0 ≤ x-y),
        abs_of_nonpos h]; ring

def mass (c : Row → ℝ) := ∑ j, c j ^ 2
def avg (c : Row → ℝ) :=
  let p := c 0 + c 1
  let q := c 0 - c 1
  let r := c 2 + c 3
  let s := c 2 - c 3
  (max |p| |r| + max |p| |s| + max |q| |r| + max |q| |s|) / 4

theorem khintchine_four (c : Row → ℝ) : mass c ≤ 2 * (avg c)^2 := by
  have h := maxima |c 0 + c 1| |c 0 - c 1| |c 2 + c 3| |c 2 - c 3|
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  simp only [sq_abs] at h
  rw [mass, four, avg]
  linarith only [h]

variable {ι : Type} [Fintype ι] (b : ι → Row → ℝ)

def linear (c : Row → ℝ) (y z w : ℝ) := c 0 + c 1*y + c 2*z + c 3*w

private lemma avg_bound (h : ∀ y z w : ℝ, (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
    (w = 1 ∨ w = -1) → ∑ i, |linear (b i) y z w| ≤ 1) : ∑ i, avg (b i) ≤ 1 := by
  have two (y w : ℝ) (hy : y = 1 ∨ y = -1) (hw : w = 1 ∨ w = -1) :
      ∑ i, max |b i 0 + b i 1*y| |b i 2 + b i 3*w| ≤ 1 := by
    have e (i : ι) : |linear (b i) y 1 w| + |linear (b i) y (-1) (-w)| =
        2 * max |b i 0 + b i 1*y| |b i 2 + b i 3*w| := by
      rw [← pm]
      simp only [linear, mul_one, mul_neg, add_assoc, sub_eq_add_neg, neg_add]
    have hn : -w = 1 ∨ -w = -1 := by rcases hw with rfl | rfl <;> norm_num
    have s := add_le_add (h y 1 w hy (.inl rfl) hw) (h y (-1) (-w) hy (.inr rfl) hn)
    rw [← sum_add_distrib] at s
    simp_rw [e, ← mul_sum] at s
    linarith
  have hp : (1:ℝ) = 1 ∨ (1:ℝ) = -1 := .inl rfl
  have hn : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1 := .inr rfl
  have s := add_le_add (add_le_add (two 1 1 hp hp) (two 1 (-1) hp hn))
    (add_le_add (two (-1) 1 hn hp) (two (-1) (-1) hn hn))
  simp only [avg, div_eq_mul_inv, ← sum_mul, sum_add_distrib, mul_one, mul_neg, sub_eq_add_neg] at s ⊢
  linarith

private lemma combine (e A M V : ℝ) (he : 0 ≤ e) (ha : 0 ≤ A) (hm : e ≤ M)
    (kh : e ≤ 2*A^2) : 2*V*e ≤ (V^2+2*M)*A := by
  rcases ha.eq_or_lt with h | h
  · subst A
    have : e = 0 := by linarith
    rw [this]; simp
  have big : e^2 ≤ M*(2*A^2) := by
    rw [sq]
    exact mul_le_mul hm kh he (he.trans hm)
  apply le_of_mul_le_mul_right _ h
  linarith only [sq_nonneg (e - V*A), big]

/-- A bilinear form with four signs on the right. Fixing the first right
sign to +1 loses nothing by symmetry. M may bound just the left influences. -/
theorem bipartite_four (box : ∀ x : ι → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
    ∀ y z w : ℝ, (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) → (w = 1 ∨ w = -1) →
    |∑ i, x i * linear (b i) y z w| ≤ 1)
    (M : ℝ) (hm : 0 ≤ M) (cap : ∀ i, mass (b i) ≤ M)
    (hv : 0 < ∑ i, mass (b i)) :
    2 ≤ 4*M / (∑ i, mass (b i))^2 := by
  have ha : ∑ i, avg (b i) ≤ 1 := by
    apply avg_bound
    intro y z w hy hz hw
    let f := fun i => linear (b i) y z w
    let x := fun i => if 0 ≤ f i then (1:ℝ) else -1
    have xs (i : ι) : x i = 1 ∨ x i = -1 := by unfold x; split <;> simp
    have eq (i : ι) : x i * linear (b i) y z w = |linear (b i) y z w| := by
      change x i * f i = |f i|
      unfold x
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (lt_of_not_ge h)]
    have t := (abs_le.mp (box x xs y z w hy hz hw)).2
    simp_rw [eq] at t
    exact t
  let V := ∑ i, mass (b i)
  have hn (i : ι) : 0 ≤ avg (b i) := by
    unfold avg
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg
      (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _)))
      (le_max_of_le_left (abs_nonneg _))) (le_max_of_le_left (abs_nonneg _))) (by norm_num)
  have ht := sum_le_sum (s := univ) (fun i _ => combine _ _ M V
    (sum_nonneg (fun j _ => sq_nonneg (b i j))) (hn i) (cap i) (khintchine_four (b i)))
  rw [← mul_sum, ← mul_sum] at ht
  have u := ht.trans (mul_le_of_le_one_right (add_nonneg (sq_nonneg V)
    (mul_nonneg (by norm_num) hm)) ha)
  apply (le_div_iff₀ (pow_pos hv 2)).mpr
  unfold V at u
  unfold mass at u ⊢
  linarith only [u]

variable [DecidableEq ι]

def across (p : ι × Row) : Finset (ι ⊕ Row) := {Sum.inl p.1, Sum.inr p.2}

omit [Fintype ι] in
private lemma across_inj : Function.Injective (across (ι := ι)) := by
  intro p q e
  have h : Sum.inl p.1 ∈ across q := e ▸ (by simp [across] : Sum.inl p.1 ∈ across p)
  have g : Sum.inr p.2 ∈ across q := e ▸ (by simp [across] : Sum.inr p.2 ∈ across p)
  exact Prod.ext (by simpa [across] using h) (by simpa [across] using g)

def bilinear := synth (fun p => chi (across p)) (fun p => b p.1 p.2)

def topBit := univ.sup' ⟨(Sum.inr 0 : ι ⊕ Row), mem_univ _⟩ (influence (bilinear b))

private lemma left_mass (i : ι) : influence (bilinear b) (Sum.inl i) = mass (b i) := by
  rw [bilinear, influence_synth _ across_inj, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp [across, mass]
  · intro j _ hj
    simp [across, Ne.symm hj]
  · simp

/-- This includes the four-cycle on four pairs, with arbitrary signs,
amplitudes and both channels allowed on every edge. -/
theorem cycle_bound (box : ∀ x, |bilinear b x| ≤ 1) (hv : 0 < variance (bilinear b)) :
    2 ≤ 4 * topBit b / (variance (bilinear b))^2 := by
  have eq : variance (bilinear b) = ∑ i, mass (b i) := by
    rw [bilinear, variance_synth _ across_inj (by intro p; simp [across]), Fintype.sum_prod_type]
    rfl
  rw [eq] at hv ⊢
  have cap (i : ι) : mass (b i) ≤ topBit b := by
    rw [← left_mass]
    exact le_sup' _ (mem_univ _)
  have nn : 0 ≤ topBit b := by
    obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero hv.ne'
    exact (show 0 ≤ mass (b i) from sum_nonneg fun j _ => sq_nonneg _).trans (cap i)
  refine bipartite_four b ?_ _ nn cap hv
  intro x hx y z w hy hz hw
  let bit := fun t : ℝ => decide (t = -1)
  have enc (t : ℝ) (h : t = 1 ∨ t = -1) : sign (bit t) = t := by
    rcases h with rfl | rfl <;> norm_num [sign, bit]
  let right : Row → Bool := fun j => if j = 0 then false else if j = 1 then bit y
    else if j = 2 then bit z else bit w
  let u : Cube (ι ⊕ Row) := Sum.elim (fun i => bit (x i)) right
  have he : bilinear b u = ∑ i, x i * linear (b i) y z w := by
    rw [bilinear, synth, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [four]
    simp +decide [across, chi, prod_pair, u, right, enc _ (hx i), enc _ hy, enc _ hz, enc _ hw,
      show sign false = 1 by rfl, linear]
    ring
  rw [← he]
  exact box u

end
end OpenRecursion.Math.Interference
