import OpenRecursionMath.Walsh
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Exclusive products on pairs of bits. Count a conflict twice, from
each route, then charge the conflict to the two influences of its site.
No independence between different routes is assumed. -/
namespace OpenRecursion.Math.Exclusive
open Finset Walsh
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- A route requests one Boolean channel at each visited site.
Opposite requests at some shared site make two routes incompatible. -/
structure Plan (I K : Type) where
  sites : K → Finset I
  side : K → I → Bool
  clash : ∀ k l, k ≠ l → ∃ i ∈ sites k, i ∈ sites l ∧ side k i ≠ side l i

variable (P : Plan I K) (w : K → ℝ)

def load (i : I) := ∑ k, if i ∈ P.sites k then w k else 0
def mass (i : I) (b : Bool) :=
  ∑ k, if i ∈ P.sites k ∧ P.side k i = b then w k else 0
def cost (k : K) := ∑ i ∈ P.sites k, mass P w i (!(P.side k i))

omit [Fintype I] [DecidableEq K] in
lemma split_load (i : I) (b : Bool) :
    load P w i = mass P w i b + mass P w i (!b) := by
  unfold load mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  cases b <;> cases e : P.side k i <;> simp [e]

omit [Fintype I] [DecidableEq K] in
lemma own (hw : ∀ k, 0 ≤ w k) (k : K) (i : I) (hi : i ∈ P.sites k) :
    w k ≤ mass P w i (P.side k i) := by
  unfold mass
  rw [← sum_filter]
  exact single_le_sum (f := w) (fun a _ => hw a) (by simp [hi])

omit [Fintype I] in
lemma cover (hw : ∀ k, 0 ≤ w k) (k : K) :
    (∑ l, w l) ≤ w k + cost P w k := by
  rw [← add_sum_erase _ _ (mem_univ k)]
  apply add_le_add_left
  unfold cost mass
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset k univ) ?_)
  · refine sum_le_sum fun l hl => ?_
    obtain ⟨i,hi,hil,hc⟩ := P.clash k l (mem_erase.mp hl).1.symm
    have e : P.side l i = !(P.side k i) := by
      cases h : P.side k i <;> cases h' : P.side l i <;> simp_all
    rw [← sum_filter]
    exact le_trans (le_refl (w l)) (by
      have mem : i ∈ (P.sites k).filter (fun j =>
          j ∈ P.sites l ∧ P.side l j = !(P.side k j)) := by simp [hi,hil,e]
      exact single_le_sum (f := fun _ => w l) (fun _ _ => hw l) mem)
  · intro l _ _
    exact sum_nonneg fun _ _ => by split <;> first | exact hw l | exact le_rfl

omit [Fintype I] [DecidableEq K] in
lemma cost_upper (hw : ∀ k, 0 ≤ w k) (d M : ℝ)
    (hne : ∀ k, (P.sites k).Nonempty) (width : ∀ k, ((P.sites k).card : ℝ) ≤ d)
    (cap : ∀ i, load P w i ≤ 2*M) (k : K) :
    cost P w k ≤ d * (2*M - w k) := by
  have point (i : I) (hi : i ∈ P.sites k) :
      mass P w i (!(P.side k i)) ≤ 2*M - w k := by
    linarith [own P w hw k i hi, split_load P w i (P.side k i), cap i]
  obtain ⟨i,hi⟩ := hne k
  have nn : 0 ≤ 2*M - w k := le_trans
    (show 0 ≤ mass P w i (!(P.side k i)) from
      sum_nonneg fun l _ => by split <;> first | exact hw l | exact le_rfl) (point i hi)
  unfold cost
  refine (sum_le_card_nsmul _ _ _ point).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (width k) nn

omit [Fintype I] [DecidableEq K] in
lemma site_identity (i : I) :
    (∑ k, if i ∈ P.sites k then w k * mass P w i (!(P.side k i)) else 0) =
      2 * mass P w i true * mass P w i false := by
  calc
    _ = mass P w i true * mass P w i false + mass P w i false * mass P w i true := by
      rw [show mass P w i true * mass P w i false =
          (∑ k, if i ∈ P.sites k ∧ P.side k i = true then w k else 0) * mass P w i false
          from rfl, sum_mul]
      conv_rhs =>
        rhs
        lhs
        unfold mass
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : i ∈ P.sites k <;> cases e : P.side k i <;> simp [h,e]
    _ = _ := by ring

omit [DecidableEq K] in
lemma count (hw : ∀ k, 0 ≤ w k) (d M : ℝ) (hm : 0 ≤ M)
    (width : ∀ k, ((P.sites k).card : ℝ) ≤ d)
    (cap : ∀ i, load P w i ≤ 2*M) :
    (∑ k, w k * cost P w k) ≤ M * (d * ∑ k, w k) := by
  have tot : ∑ i, load P w i ≤ d * ∑ k, w k := by
    unfold load
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (width k) (hw k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tot hm)
  have expand (k : K) : w k * cost P w k =
      ∑ i, if i ∈ P.sites k then w k * mass P w i (!(P.side k i)) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, cost, mul_sum]
  simp only [expand]
  rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [site_identity]
  have nn : 0 ≤ load P w i := sum_nonneg fun k _ => by split <;> first | exact hw k | exact le_rfl
  have h := mul_le_mul_of_nonneg_left (cap i) nn
  rw [split_load P w i true] at h ⊢
  simp only [Bool.not_true] at h ⊢
  linarith [sq_nonneg (mass P w i true - mass P w i false)]

/-- Any such weighted family of width at most d has total mass ≤ (d+1)M
whenever each site has load ≤ 2M. Widths need not be equal. -/
theorem packing (hw : ∀ k, 0 ≤ w k) (d M : ℝ) (hd : 1 ≤ d) (hm : 0 ≤ M)
    (hne : ∀ k, (P.sites k).Nonempty) (width : ∀ k, ((P.sites k).card : ℝ) ≤ d)
    (cap : ∀ i, load P w i ≤ 2*M) :
    ∑ k, w k ≤ (d+1)*M := by
  let E := ∑ k, w k
  have nn : 0 ≤ E := sum_nonneg fun k _ => hw k
  rcases nn.eq_or_lt with e | he
  · change E ≤ _
    rw [← e]
    exact mul_nonneg (by linarith) hm
  have h (k : K) : d*E * w k ≤ 2*d*M * w k + (d-1) * (w k * cost P w k) := by
    have l : E ≤ w k + cost P w k := cover P w hw k
    have u := cost_upper P w hw d M hne width cap k
    have a : d*E ≤ 2*d*M + (d-1)*cost P w k := by
      linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ d by linarith)]
    linarith [mul_le_mul_of_nonneg_right a (hw k)]
  have s := sum_le_sum (s := univ) (fun k _ => h k)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
  have t := mul_le_mul_of_nonneg_left (count P w hw d M hm width cap)
    (sub_nonneg.mpr hd)
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < d by linarith) he)
  unfold E at *
  linarith

abbrev Input (I : Type) := Cube (I × Bool)

lemma mono {f g : Input I → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma translate (i : I × Bool) (f : Input I → ℝ) :
    mean (fun x => f (flip i x)) = mean f := by
  unfold mean
  rw [← mul_sum, ← mul_sum]
  exact congrArg _ (Equiv.sum_comp (Function.Involutive.toPerm _ (flip_twice i)) f)

lemma square_bound (a b c d : ℝ) :
    ((a-d)/2)^2 + ((b-c)/2)^2 ≤
    (((a-b)/2)^2 + ((c-d)/2)^2) + (((a-c)/2)^2 + ((b-d)/2)^2) := by
  linarith [sq_nonneg (a-b-c+d)]

lemma mean_add (f g : Input I → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, mul_add, sum_add_distrib]

/-- A simultaneous flip costs at most the sum of the two individual influences.
Average the two diagonals and all four edges of a square. -/
lemma both (f : Input I → ℝ) (a b : I × Bool) :
    mean (fun x => ((f x - f (flip b (flip a x)))/2)^2) ≤
      influence f a + influence f b := by
  let D := fun x => ((f x - f (flip b (flip a x)))/2)^2
  let A := fun x => ((f x - f (flip a x))/2)^2
  let B := fun x => ((f x - f (flip b x))/2)^2
  have commute (x : Input I) : flip a (flip b x) = flip b (flip a x) := by
    funext i
    simp only [Walsh.flip]
    split_ifs <;> rfl
  have e : mean (fun x => D x + D (flip a x)) ≤
      mean (fun x => (A x + A (flip b x)) + (B x + B (flip a x))) := by
    apply mono
    intro x
    simp only [D,A,B, (flip_twice a) x, commute x]
    exact square_bound _ _ _ _
  rw [mean_add, mean_add, mean_add, mean_add, translate, translate, translate] at e
  change mean D ≤ mean A + mean B
  linarith

variable (route : Input I → K) (f : Input I → ℝ)

def energy (k : K) := mean fun x => if route x = k then f x ^ 2 else 0

omit [Fintype K] in
lemma energy_nn (k : K) : 0 ≤ energy route f k := by
  unfold energy mean
  refine sum_nonneg fun x _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  dsimp only
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma collect (g : K → ℝ) :
    ∑ k, g k * energy route f k = mean (fun x => g (route x) * (f x)^2) := by
  unfold energy mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (route x)]
  · rw [if_pos rfl]; ring
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

lemma total : ∑ k, energy route f k = mean (fun x => (f x)^2) := by
  simpa using collect route f (fun _ => 1)

lemma charge (odd : ∀ x i, i ∈ P.sites (route x) →
      f (flip (i,true) (flip (i,false) x)) = -f x) (i : I) :
    load P (energy route f) i ≤ influence f (i,false) + influence f (i,true) := by
  have e := collect route f (fun k => if i ∈ P.sites k then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at e
  rw [load, e]
  refine le_trans (mono fun x => ?_) (both f (i,false) (i,true))
  split
  next h => rw [odd x i h]; exact le_of_eq (by ring)
  next => exact sq_nonneg _

/-- Applies to routes with opposed channel requests and sign reversal at
each visited pair, even when branches share downstream sites. On a zero
input the assigned route must also obey the flip law. -/
theorem obstruction (d M : ℝ) (hd : 3 ≤ d)
    (hne : ∀ k, (P.sites k).Nonempty) (width : ∀ k, ((P.sites k).card : ℝ) ≤ d)
    (odd : ∀ x i, i ∈ P.sites (route x) →
      f (flip (i,true) (flip (i,false) x)) = -f x)
    (box : ∀ x, |f x| ≤ 1) (hv : 0 < variance f)
    (hm : 0 ≤ M) (mx : ∀ i, influence f i ≤ M) :
    16/9 < d^2 / (d+1) ∧ d^2 / (d+1) ≤ d^2 * M / (variance f)^2 := by
  have cap (i : I) : load P (energy route f) i ≤ 2*M := by
    linarith [charge P route f odd i, mx (i,false), mx (i,true)]
  have h := packing P _ (energy_nn route f) d M (by linarith) hm hne width cap
  rw [total] at h
  have small : mean (fun x => (f x)^2) ≤ 1 := by
    have e : mean (fun _ : Input I => (1 : ℝ)) = 1 := by
      have hn : (Fintype.card (Input I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [mean, Input, nsmul_eq_mul] at hn ⊢
    refine le_trans (mono fun x => ?_) e.le
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (box x)
  have v : variance f ≤ mean (fun x => (f x)^2) := sub_le_self _ (sq_nonneg _)
  have v2 : variance f ^ 2 ≤ (d+1)*M := by
    linarith [mul_le_mul_of_nonneg_left (v.trans small) hv.le]
  constructor
  · apply (lt_div_iff₀ (by linarith : 0 < d+1)).mpr
    linarith [sq_nonneg (d-3)]
  · apply (div_le_div_iff₀ (by linarith : 0 < d+1) (pow_pos hv 2)).mpr
    linarith [mul_le_mul_of_nonneg_left v2 (sq_nonneg d)]

/-! Concrete weighted products. A pair outputs its first sign if its parity
matches the request. False selects equal bits and true selects unequal bits.
Each route visits any given site at most once. -/
def parity (x : Input I) (i : I) : Bool := xor (x (i,false)) (x (i,true))
def live (x : Input I) (k : K) : Prop :=
  ∀ i ∈ P.sites k, parity x i = P.side k i

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] in
lemma exclusive (x : Input I) {k l : K} (a : live P x k) (b : live P x l) : k = l := by
  by_contra h
  obtain ⟨i,hi,hj,neq⟩ := P.clash k l h
  exact neq ((a i hi).symm.trans (b i hj))

variable [Nonempty K]

/-- The arbitrary fallback on an idle input carries zero energy. -/
def pick (L : K → Prop) : K := by
  classical
  exact if h : ∃ k, L k then Classical.choose h else Classical.arbitrary K
def choose (x : Input I) : K := pick (live P x)

def value (x : Input I) : ℝ := by
  classical
  exact if ∃ k, live P x k then
    w (choose P x) * chi (P.sites (choose P x)) (fun i => x (i,false))
  else 0

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
lemma bounded (hw : ∀ k, |w k| ≤ 1) (x : Input I) : |value P w x| ≤ 1 := by
  unfold value
  split
  · rw [abs_mul, chi, abs_prod]
    have e (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
    simp only [e, prod_const_one, mul_one]
    exact hw _
  · norm_num

omit [Fintype I] [DecidableEq K] in
lemma reverses (x : Input I) (i : I) (hi : i ∈ P.sites (choose P x)) :
    value P w (flip (i,true) (flip (i,false) x)) = -value P w x := by
  let y := Walsh.flip (i,true) (Walsh.flip (i,false) x)
  have eq : parity y = parity x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [parity, y, Walsh.flip]
    · simp [parity, y, Walsh.flip, h]
  have e : (fun j => y (j,false)) = Walsh.flip i (fun j => x (j,false)) := by
    funext j
    simp [y, Walsh.flip]
  change value P w y = -value P w x
  have hl : live P y = live P x := by funext k; simp only [live, eq]
  have hc : choose P y = choose P x := by simp only [choose, hl]
  unfold value
  rw [hl, hc, e, chi_flip, if_pos hi]
  split <;> simp

/-- No choice of amplitudes or reuse across branches escapes the bound
at a width cap d ≥ 3. M may be taken as the actual maximum. -/
theorem weighted (d M : ℝ) (hd : 3 ≤ d)
    (hne : ∀ k, (P.sites k).Nonempty) (width : ∀ k, ((P.sites k).card : ℝ) ≤ d)
    (hw : ∀ k, |w k| ≤ 1) (hv : 0 < variance (value P w))
    (hm : 0 ≤ M) (mx : ∀ i, influence (value P w) i ≤ M) :
    16/9 < d^2 / (d+1) ∧ d^2 / (d+1) ≤ d^2 * M / (variance (value P w))^2 :=
  obstruction P (choose P) (value P w) d M hd hne width (reverses P w)
    (bounded P w hw) hv hm mx

end
end OpenRecursion.Math.Exclusive
