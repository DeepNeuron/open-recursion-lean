import OpenRecursionMath.Walsh
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A degree-two path on 8q bits. We count six masks per copy and use
Walsh orthogonality on the whole cube, with no reduction over inputs. -/

namespace OpenRecursion.Math.QuarticEscape
open Finset Walsh Coherence
noncomputable section

abbrev Bit (q : ℕ) := Fin q × Fin 8
abbrev Term (q : ℕ) := Fin q × Fin 6

/-- The first four terms form a matching. The last two cross the first pair. -/
def localMask : Fin 6 → Finset (Fin 8)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}
  | 3 => {6, 7}
  | 4 => {0, 3}
  | 5 => {1, 2}

def weight (t : ℝ) (k : Fin 6) : ℝ := if k = 4 then t else if k = 5 then -t else 1

variable {q : ℕ}

def tag (r : Fin q) : Fin 8 ↪ Bit q := ⟨fun j => (r, j), fun _ _ h => (Prod.mk.inj h).2⟩

def mask (k : Term q) : Finset (Bit q) := (localMask k.2).map (tag k.1)

theorem degree_two (k : Term q) : (mask k).card = 2 := by
  rw [mask, card_map]
  exact (show ∀ j, (localMask j).card = 2 by decide) k.2

lemma mask_ne (k : Term q) : (mask k).Nonempty := by
  rw [← card_pos, degree_two]
  decide

lemma incidence (r s : Fin q) (i : Fin 8) (k : Fin 6) :
    (r, i) ∈ mask (s, k) ↔ r = s ∧ i ∈ localMask k := by
  simp [mask, mem_map, tag, eq_comm, and_comm]

theorem distinct : Function.Injective (mask (q := q)) := by
  rintro ⟨r, i⟩ ⟨s, j⟩ e
  obtain ⟨⟨p, u⟩, h⟩ := mask_ne (r, i)
  have h' := h
  rw [e] at h'
  have hrs := ((incidence _ _ _ _).mp h).1.symm.trans ((incidence _ _ _ _).mp h').1
  subst s
  have inj : ∀ k l, localMask k = localMask l → k = l := by decide
  exact Prod.ext rfl (inj i j (map_injective (tag r) e))

def coeff (q : ℕ) (t : ℝ) (k : Term q) : ℝ := weight t k.2 / (4 * q)

def value (q : ℕ) (t : ℝ) : Cube (Bit q) → ℝ :=
  synth (fun k => chi (mask k)) (coeff q t)

private lemma six (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]
  ring

theorem zero_mean (q : ℕ) (t : ℝ) : mean (value q t) = 0 :=
  mean_synth _ mask_ne

theorem variance_formula (hq : 0 < q) (t : ℝ) :
    variance (value q t) = (1 + t^2/2) / (4 * q) := by
  have h : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [value, variance_synth _ distinct mask_ne, Fintype.sum_prod_type]
  simp only [six, coeff]
  simp +decide [weight, sum_const, nsmul_eq_mul]
  field_simp
  ring

private lemma local_load (i : Fin 8) (t d : ℝ) :
    (∑ k, if i ∈ localMask k then (weight t k / d)^2 else 0) =
      (if i.val < 4 then 1 + t^2 else 1) / d^2 := by
  rw [six]
  fin_cases i <;> simp +decide [localMask, weight, div_pow] <;> ring

theorem influence_formula (t : ℝ) (r : Fin q) (i : Fin 8) :
    influence (value q t) (r, i) =
      (if i.val < 4 then 1 + t^2 else 1) / (4 * (q : ℝ))^2 := by
  rw [value, influence_synth _ distinct, Fintype.sum_prod_type]
  simp only [incidence, coeff]
  rw [sum_eq_single r]
  · simp only [eq_self_iff_true, true_and]
    exact local_load _ _ _
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- A concrete maximizing bit, also at t = 0 where all bits tie. -/
def first (hq : 0 < q) : Bit q := (⟨0, hq⟩, 0)

theorem maximum (hq : 0 < q) (t : ℝ) :
    influence (value q t) (first hq) = (1 + t^2) / (4 * (q : ℝ))^2 ∧
    ∀ i, influence (value q t) i ≤ influence (value q t) (first hq) := by
  unfold first
  rw [influence_formula, if_pos (by decide)]
  refine ⟨rfl, ?_⟩
  rintro ⟨r,i⟩
  rw [influence_formula]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  split
  · exact le_rfl
  · linarith [sq_nonneg t]

/-- The numerator of one copy, in the coordinate order of the eight-bit witness. -/
def block (t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  x 0*x 1 + x 2*x 3 + x 4*x 5 + x 6*x 7 + t*(x 0*x 3 - x 1*x 2)

def signs (x : Cube (Bit q)) (r : Fin q) (i : Fin 8) := sign (x (r,i))

theorem value_eq (q : ℕ) (t : ℝ) (x : Cube (Bit q)) :
    value q t x = (∑ r, block t (signs x r)) / (4 * q) := by
  rw [value, synth, Fintype.sum_prod_type, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [six]
  simp only [chi, mask, prod_map, coeff]
  simp (disch := decide) [localMask, prod_pair, tag, weight, signs, block]
  ring

private lemma unit_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Equal parities retain their sum. Opposite parities leave just 2tw. -/
private lemma pair_bound (u v w t : ℝ) (hu : u = 1 ∨ u = -1)
    (hv : v = 1 ∨ v = -1) (hw : w = 1 ∨ w = -1) (lo : -1 ≤ t) (hi : t ≤ 1) :
    -2 ≤ u + v + t*(w - w*u*v) ∧ u + v + t*(w - w*u*v) ≤ 2 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> constructor <;> linarith

lemma block_bound (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1)
    (x : Fin 8 → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    -4 ≤ block t x ∧ block t x ≤ 4 := by
  have sq1 (i : Fin 8) : x i ^ 2 = 1 := by
    rcases hx i with h | h <;> rw [h] <;> norm_num
  have cross : x 0*x 3*(x 0*x 1)*(x 2*x 3) = x 1*x 2 := by
    calc
      _ = x 0^2 * x 3^2 * (x 1 * x 2) := by ring
      _ = _ := by rw [sq1, sq1, one_mul, one_mul]
  have h := pair_bound _ _ _ t (unit_mul (hx 0) (hx 1))
    (unit_mul (hx 2) (hx 3)) (unit_mul (hx 0) (hx 3)) lo hi
  rw [cross] at h
  have tail (i j : Fin 8) : -1 ≤ x i*x j ∧ x i*x j ≤ 1 := by
    rcases unit_mul (hx i) (hx j) with e | e <;> rw [e] <;> norm_num
  unfold block
  constructor <;> linarith [tail 4 5, tail 6 7]

theorem bounded (hq : 0 < q) (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1)
    (x : Cube (Bit q)) : -1 ≤ value q t x ∧ value q t x ≤ 1 := by
  have hp : 0 < 4 * (q : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hq)
  have hb (r : Fin q) := block_bound t lo hi (signs x r) (fun i => sign_cases _)
  rw [value_eq, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · calc
      _ = ∑ _ : Fin q, (-4 : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun r _ => (hb r).1
  · calc
      _ ≤ ∑ _ : Fin q, (4 : ℝ) := sum_le_sum fun r _ => (hb r).2
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- An affine path in the box is constant at any original contact,
since its values at t and -t average to the original value. -/
theorem contacts (hq : 0 < q) (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1)
    (x : Cube (Bit q)) (hc : value q 0 x = 1 ∨ value q 0 x = -1) :
    value q t x = value q 0 x := by
  have mid : value q t x + value q (-t) x = 2 * value q 0 x := by
    simp only [value_eq, ← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold block
    ring
  have h := bounded hq t lo hi x
  have h' := bounded hq (-t) (by linarith) (by linarith) x
  rcases hc with e | e <;> linarith

/-- All 8q coordinates have strictly positive influence, including at t = 0. -/
theorem all_active (hq : 0 < q) (t : ℝ) (i : Bit q) :
    0 < influence (value q t) i := by
  obtain ⟨r, j⟩ := i
  rw [influence_formula]
  apply div_pos
  · split <;> linarith [sq_nonneg t]
  · exact pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hq)) 2

def maxInfluence (hq : 0 < q) (t : ℝ) : ℝ :=
  univ.sup' ⟨first hq, mem_univ _⟩ (influence (value q t))

theorem max_formula (hq : 0 < q) (t : ℝ) :
    maxInfluence hq t = (1 + t^2) / (4 * (q : ℝ))^2 := by
  obtain ⟨he, hm⟩ := maximum hq t
  rw [← he]
  exact le_antisymm (Finset.sup'_le _ _ (fun i _ => hm i)) (le_sup' _ (mem_univ _))

theorem variance_pos (hq : 0 < q) (t : ℝ) : 0 < variance (value q t) := by
  rw [variance_formula hq]
  exact div_pos (by linarith [sq_nonneg t]) (mul_pos (by norm_num) (Nat.cast_pos.mpr hq))

/-- Degree cap two, using the actual maximum over the coordinate type. -/
def ratio (hq : 0 < q) (t : ℝ) : ℝ :=
  4 * maxInfluence hq t / (variance (value q t))^2

theorem quartic_identity (hq : 0 < q) (t : ℝ) :
    4 - ratio hq t = t^4 / (1 + t^2/2)^2 := by
  have h : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hp : 0 < 1 + t^2/2 := by linarith [sq_nonneg t]
  rw [ratio, max_formula, variance_formula hq]
  field_simp [hp.ne']
  ring

theorem endpoint (hq : 0 < q) : ratio hq 1 = 32/9 := by
  have h := quartic_identity hq 1
  norm_num at h ⊢
  linarith

/-- For every positive copy count the same path has exactly quartic gain.
This concerns one direction, not optimality among all perturbations. -/
theorem fourth_order_escape (hq : 0 < q) (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1)
    (ht : t ≠ 0) :
    (∀ x, (-1 ≤ value q t x ∧ value q t x ≤ 1) ∧
      ((value q 0 x = 1 ∨ value q 0 x = -1) → value q t x = value q 0 x)) ∧
    0 < variance (value q t) ∧ (∀ i, 0 < influence (value q t) i) ∧
    ratio hq 0 - ratio hq t = t^4 / (1 + t^2/2)^2 ∧ ratio hq t < ratio hq 0 := by
  have h0 : ratio hq 0 = 4 := by
    have h := quartic_identity hq 0
    norm_num at h
    linarith
  have hp : 0 < t^4 / (1 + t^2/2)^2 := by
    rw [show t^4 = (t^2)^2 by ring]
    exact div_pos (pow_pos (sq_pos_of_ne_zero ht) 2) (pow_pos (by linarith [sq_nonneg t]) 2)
  refine ⟨fun x => ⟨bounded hq t lo hi x, contacts hq t lo hi x⟩,
    variance_pos hq t, all_active hq t, ?_, ?_⟩
  · rw [h0, quartic_identity]
  · linarith [quartic_identity hq t]

end
end OpenRecursion.Math.QuarticEscape
