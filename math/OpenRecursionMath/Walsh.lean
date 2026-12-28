import OpenRecursionMath.Rank
import Mathlib.Data.Fintype.Pi

/-! Uniform Boolean cube moments for an arbitrary finite list of distinct masks.
The sums over inputs stay symbolic. Flipping one bit pairs opposite summands. -/

namespace OpenRecursion.Math.Walsh
open Finset Coherence
noncomputable section

abbrev Cube (ι : Type) := ι → Bool

variable {ι : Type} [DecidableEq ι]

def sign (b : Bool) : ℝ := if b then -1 else 1

lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

def chi (s : Finset ι) (x : Cube ι) : ℝ := ∏ j ∈ s, sign (x j)

def flip (i : ι) (x : Cube ι) : Cube ι := fun j => if j = i then !(x j) else x j

lemma flip_twice (i : ι) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip, h]

lemma chi_flip (i : ι) (s : Finset ι) (x : Cube ι) :
    chi s (flip i x) = if i ∈ s then -chi s x else chi s x := by
  have away (u : Finset ι) (hu : i ∉ u) : chi u (flip i x) = chi u x := by
    refine prod_congr rfl fun j hj => ?_
    simp [flip, show j ≠ i from fun e => hu (e ▸ hj)]
  split
  next hi =>
    have he := away (s.erase i) (by simp)
    unfold chi at he ⊢
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s (fun j => sign (x j)) hi, he]
    have hn : sign (flip i x i) = -sign (x i) := by
      simp only [flip, if_pos rfl]
      cases x i <;> simp [sign]
    rw [hn, neg_mul]
  next hi => exact away s hi

variable [Fintype ι]

def mean (f : Cube ι → ℝ) : ℝ :=
  ∑ x, (Fintype.card (Cube ι) : ℝ)⁻¹ * f x

def variance (f : Cube ι → ℝ) : ℝ :=
  mean (fun x => (f x)^2) - (mean f)^2

def influence (f : Cube ι → ℝ) (i : ι) : ℝ :=
  mean fun x => ((f x - f (flip i x)) / 2)^2

lemma cancel (i : ι) (f : Cube ι → ℝ) (h : ∀ x, f (flip i x) = -f x) :
    mean f = 0 := by
  have e : ∑ x, f (flip i x) = ∑ x, f x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (flip_twice i)) f
  simp only [h, sum_neg_distrib] at e
  unfold mean
  rw [← mul_sum, show ∑ x, f x = 0 by linarith, mul_zero]

theorem orthogonal (s t : Finset ι) :
    mean (fun x => chi s x * chi t x) = if s = t then 1 else 0 := by
  split
  next h =>
    subst t
    have one (x : Cube ι) : chi s x * chi s x = 1 := by
      unfold chi
      rw [← prod_mul_distrib]
      refine prod_eq_one fun j _ => ?_
      rcases sign_cases (x j) with e | e <;> rw [e] <;> ring
    have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [mean, one, nsmul_eq_mul, hn]
  next h =>
    rw [Finset.ext_iff] at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply cancel i
    intro x
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [chi_flip, hs, ht] at hi ⊢

variable {K : Type} [Fintype K] [DecidableEq K]
  {mask : K → Finset ι} (a : K → ℝ)

omit [DecidableEq K] in
theorem mean_synth (ne : ∀ k, (mask k).Nonempty) :
    mean (synth (fun k => chi (mask k)) a) = 0 := by
  unfold mean synth
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  obtain ⟨i, hi⟩ := ne k
  change mean (fun x => a k * chi (mask k) x) = 0
  apply cancel i
  simp [chi_flip, hi]

theorem energy (inj : Function.Injective mask) :
    mean (fun x => (synth (fun k => chi (mask k)) a x)^2) = ∑ k, (a k)^2 := by
  simp only [sq]
  apply Coherence.parseval
  intro k l
  change mean (fun x => chi (mask k) x * chi (mask l) x) = _
  simp only [orthogonal, inj.eq_iff]

theorem variance_synth (inj : Function.Injective mask) (ne : ∀ k, (mask k).Nonempty) :
    variance (synth (fun k => chi (mask k)) a) = ∑ k, (a k)^2 := by
  simp [variance, energy a inj, mean_synth a ne]

/-- The half-difference keeps exactly the masks containing the flipped bit. -/
theorem influence_synth (inj : Function.Injective mask) (i : ι) :
    influence (synth (fun k => chi (mask k)) a) i =
      ∑ k, if i ∈ mask k then (a k)^2 else 0 := by
  let b := fun k => if i ∈ mask k then a k else 0
  have deriv (x : Cube ι) :
      (synth (fun k => chi (mask k)) a x -
       synth (fun k => chi (mask k)) a (flip i x)) / 2 =
      synth (fun k => chi (mask k)) b x := by
    unfold synth
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : i ∈ mask k <;> simp [b, chi_flip, h]
    ring
  unfold influence
  simp only [deriv, energy b inj]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i ∈ mask k <;> simp [b, h]

end
end OpenRecursion.Math.Walsh
