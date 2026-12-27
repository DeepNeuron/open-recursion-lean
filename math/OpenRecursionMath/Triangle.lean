import OpenRecursionMath.Walsh
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! An odd cycle of three mutually exclusive products on six signs.
Only masks and bit positions are inspected. No cube is enumerated. -/
namespace OpenRecursion.Math.Triangle
open Finset Walsh Coherence
noncomputable section

def plus (a b : ℝ) := (a+b)/2
def minus (a b : ℝ) := (a-b)/2
def gate (a b c d e f : ℝ) :=
  plus a b * minus c d + plus c d * minus e f + plus e f * minus a b

/-- Exactly one of the two channels in a pair passes its first sign. -/
lemma channels (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (plus a b = a ∧ minus a b = 0) ∨ (plus a b = 0 ∧ minus a b = a) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [plus, minus]

lemma unit_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    -1 ≤ a*b ∧ a*b ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma gate_bound {a b c d e f : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    -1 ≤ gate a b c d e f ∧ gate a b c d e f ≤ 1 := by
  have ac := unit_mul ha hc
  have ce := unit_mul hc he
  have ea := unit_mul he ha
  rcases channels a b ha hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases channels c d hc hd with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    rcases channels e f he hf with ⟨h₅,h₆⟩ | ⟨h₅,h₆⟩ <;>
    simp [gate, h₁,h₂,h₃,h₄,h₅,h₆] <;> assumption

abbrev Bit (k : ℕ) := Fin k × Fin 6
abbrev Term (k : ℕ) := Fin k × Fin 12

def pair : Fin 12 → Finset (Fin 6)
  | 0 => {0,2}
  | 1 => {0,3}
  | 2 => {1,2}
  | 3 => {1,3}
  | 4 => {2,4}
  | 5 => {2,5}
  | 6 => {3,4}
  | 7 => {3,5}
  | 8 => {4,0}
  | 9 => {4,1}
  | 10 => {5,0}
  | 11 => {5,1}

variable {k : ℕ}

def tag (r : Fin k) : Fin 6 ↪ Bit k :=
  ⟨fun j => (r,j), fun _ _ h => (Prod.mk.inj h).2⟩
def mask (i : Term k) := (pair i.2).map (tag i.1)
def weight (i : Fin 12) : ℝ := if i.val % 2 = 0 then 1 else -1
def coeff (k : ℕ) (i : Term k) : ℝ := weight i.2 / (4*k)
def value (k : ℕ) : Cube (Bit k) → ℝ := synth (fun i => chi (mask i)) (coeff k)

theorem degree_two (i : Term k) : (mask i).card = 2 := by
  rw [mask, card_map]
  exact (show ∀ j, (pair j).card = 2 by decide) i.2

lemma ne (i : Term k) : (mask i).Nonempty := by
  rw [← card_pos, degree_two]
  decide

lemma incidence (r s : Fin k) (j : Fin 6) (i : Fin 12) :
    (r,j) ∈ mask (s,i) ↔ r = s ∧ j ∈ pair i := by
  simp [mask, mem_map, tag, eq_comm, and_comm]

theorem distinct : Function.Injective (mask (k := k)) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ e
  obtain ⟨⟨p,u⟩, h⟩ := ne (r,i)
  have h' := h
  rw [e] at h'
  have hrs := ((incidence _ _ _ _).mp h).1.symm.trans ((incidence _ _ _ _).mp h').1
  subst s
  have inj : ∀ a b, pair a = pair b → a = b := by decide
  exact Prod.ext rfl (inj i j (map_injective (tag r) e))

def bitSign (x : Cube (Bit k)) (r : Fin k) (i : Fin 6) := sign (x (r,i))
def block (x : Cube (Bit k)) (r : Fin k) :=
  let z := bitSign x r
  gate (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

private lemma twelve (f : Fin 12 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
      f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show (univ : Finset (Fin 12)) = {0,1,2,3,4,5,6,7,8,9,10,11} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]
  ring

theorem value_eq (x : Cube (Bit k)) :
    value k x = (∑ r, block x r) / k := by
  rw [value, synth, Fintype.sum_prod_type, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [twelve]
  simp only [chi, mask, prod_map, coeff]
  simp +decide (disch := decide) [pair, prod_pair, tag, weight, block, bitSign, gate, plus, minus]
  ring

theorem bounded (hk : 0 < k) (x : Cube (Bit k)) :
    -1 ≤ value k x ∧ value k x ≤ 1 := by
  have h : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb (r : Fin k) : -1 ≤ block x r ∧ block x r ≤ 1 :=
    gate_bound (sign_cases _) (sign_cases _) (sign_cases _)
      (sign_cases _) (sign_cases _) (sign_cases _)
  rw [value_eq, le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · calc
      _ = ∑ _ : Fin k, (-1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun r _ => (hb r).1
  · calc
      _ ≤ ∑ _ : Fin k, (1 : ℝ) := sum_le_sum fun r _ => (hb r).2
      _ = _ := by simp [nsmul_eq_mul]

theorem zero_mean (k : ℕ) : mean (value k) = 0 := mean_synth _ ne

lemma coeff_sq (i : Term k) : (coeff k i)^2 = 1 / (4 * (k : ℝ))^2 := by
  unfold coeff weight
  rw [div_pow]
  split <;> norm_num

theorem variance_formula (hk : 0 < k) : variance (value k) = 3 / (4*k) := by
  have h : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [value, variance_synth _ distinct ne, Fintype.sum_prod_type]
  simp [coeff_sq, nsmul_eq_mul]
  field_simp
  ring

theorem influence_formula (hk : 0 < k) (i : Bit k) :
    influence (value k) i = 1 / (4 * (k : ℝ)^2) := by
  obtain ⟨r,j⟩ := i
  have h : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [value, influence_synth _ distinct, Fintype.sum_prod_type]
  simp only [incidence, coeff_sq]
  rw [sum_eq_single r]
  · simp only [eq_self_iff_true, true_and]
    have count : ∀ u : Fin 6, (univ.filter (fun a => u ∈ pair a)).card = 4 := by decide
    rw [← sum_filter, sum_const, count, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

def maxInfluence (hk : 0 < k) :=
  univ.sup' ⟨((⟨0,hk⟩ : Fin k), (0 : Fin 6)), mem_univ _⟩ (influence (value k))

theorem max_formula (hk : 0 < k) :
    maxInfluence hk = 1 / (4 * (k : ℝ)^2) :=
  Finset.sup'_eq_of_forall _ _ (fun i _ => influence_formula hk i)

def ratio (hk : 0 < k) : ℝ := 4 * maxInfluence hk / (variance (value k))^2

theorem triangle (hk : 0 < k) :
    (∀ x, -1 ≤ value k x ∧ value k x ≤ 1) ∧ ratio hk = 16/9 ∧ ratio hk < 2 := by
  have h : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have he : ratio hk = 16/9 := by
    rw [ratio, max_formula, variance_formula hk]
    field_simp
    ring
  exact ⟨bounded hk, he, by rw [he]; norm_num⟩

end
#print axioms triangle
#print axioms degree_two
end OpenRecursion.Math.Triangle
