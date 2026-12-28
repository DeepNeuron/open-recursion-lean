import OpenRecursionMath.Triangle

/-! Depth h uses h independent six-bit layers. All branches at a given
depth share the same continuation. A nonzero product requires one active
edge at every layer. The expansion below never lists vertices. -/
namespace OpenRecursion.Math.TriangleHierarchy
open Finset Walsh Coherence
noncomputable section
abbrev Bit (h : ℕ) := Fin h × Triangle.Bit 1
abbrev Term (h : ℕ) := Fin h → Triangle.Term 1
variable {h : ℕ}

def layer (x : Cube (Bit h)) (r : Fin h) := Triangle.value 1 (fun j => x (r,j))
def value (h : ℕ) (x : Cube (Bit h)) := ∏ r, layer x r

theorem bounded (x : Cube (Bit h)) : |value h x| ≤ 1 := by
  rw [value, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun r _ =>
    abs_le.mpr (Triangle.bounded (by decide : 0 < 1) (fun j => x (r,j)))

def tag (r : Fin h) : Triangle.Bit 1 ↪ Bit h :=
  ⟨fun j => (r,j), fun _ _ e => (Prod.mk.inj e).2⟩
def part (k : Term h) (r : Fin h) := (Triangle.mask (k r)).map (tag r)
def mask (k : Term h) := univ.biUnion (part k)
def coeff (k : Term h) := ∏ r, Triangle.coeff 1 (k r)

lemma mem_part (k : Term h) (i r : Fin h) (j : Triangle.Bit 1) :
    (i,j) ∈ part k r ↔ i = r ∧ j ∈ Triangle.mask (k r) := by
  simp only [part, mem_map, tag, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,e,a⟩
    exact ⟨e.symm, a ▸ hu⟩
  · rintro ⟨e, hj⟩
    exact ⟨j,hj,e.symm,rfl⟩

lemma disjoint (k : Term h) :
    (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint (part k) := by
  intro r _ s _ hrs
  apply Finset.disjoint_left.mpr
  rintro ⟨i,j⟩ a b
  exact hrs (((mem_part k i r j).mp a).1.symm.trans ((mem_part k i s j).mp b).1)

theorem degree (k : Term h) : (mask k).card = 2*h := by
  rw [mask, card_biUnion (disjoint k)]
  simp [part, Triangle.degree_two, Nat.mul_comm]

lemma ne (hh : 0 < h) (k : Term h) : (mask k).Nonempty := by
  rw [← card_pos, degree]
  exact Nat.mul_pos (by decide) hh

lemma incidence (k : Term h) (r : Fin h) (j : Triangle.Bit 1) :
    (r,j) ∈ mask k ↔ j ∈ Triangle.mask (k r) := by
  simp [mask, mem_biUnion, mem_part]

theorem distinct : Function.Injective (mask (h := h)) := by
  intro k l e
  funext r
  apply Triangle.distinct
  ext j
  rw [← incidence, ← incidence, e]

theorem expansion (h : ℕ) :
    value h = synth (fun k => chi (mask k)) coeff := by
  funext x
  unfold value layer Triangle.value synth
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib]
  simp only [coeff, chi, mask]
  rw [prod_biUnion (disjoint k)]
  simp [part, prod_map, tag]

lemma square (k : Term h) : (coeff k)^2 = (1/16 : ℝ)^h := by
  rw [coeff, ← prod_pow]
  simp only [Triangle.coeff_sq, prod_const, card_univ, Fintype.card_fin]
  congr 1
  norm_num

theorem zero_mean (hh : 0 < h) : mean (value h) = 0 := by
  rw [expansion]
  exact mean_synth _ (ne hh)

theorem variance_formula (hh : 0 < h) :
    variance (value h) = (3/4 : ℝ)^h := by
  rw [expansion, variance_synth _ distinct (ne hh)]
  simp only [square, sum_const, card_univ, nsmul_eq_mul]
  have card : Fintype.card (Term h) = 12^h := by
    simp [Term, Triangle.Term, Fintype.card_fun]
  rw [card]
  push_cast
  rw [← mul_pow]
  norm_num

/-- Mark one factor with the membership test. The other factors are unchanged. -/
theorem influence_formula (r : Fin h) (j : Triangle.Bit 1) :
    influence (value h) (r,j) = (3/4 : ℝ)^h / 3 := by
  let g := fun (i : Fin h) (k : Triangle.Term 1) =>
    if i = r then (if j ∈ Triangle.mask k then (Triangle.coeff 1 k)^2 else 0)
    else (Triangle.coeff 1 k)^2
  have marked (k : Term h) :
      (if (r,j) ∈ mask k then (coeff k)^2 else 0) = ∏ i, g i (k i) := by
    rw [coeff, ← prod_pow, ← mul_prod_erase univ _ (mem_univ r),
      ← mul_prod_erase univ (fun i => g i (k i)) (mem_univ r)]
    have other : (∏ i ∈ univ.erase r, g i (k i)) =
        ∏ i ∈ univ.erase r, (Triangle.coeff 1 (k i))^2 := by
      refine prod_congr rfl fun i hi => ?_
      simp [g, (mem_erase.mp hi).1]
    rw [other]
    by_cases hj : j ∈ Triangle.mask (k r) <;> simp [incidence, g, hj]
  have l : ∑ k, (Triangle.coeff 1 k)^2 = (3/4 : ℝ) := by
    have hv := Triangle.variance_formula (by decide : 0 < 1)
    rw [Triangle.value, variance_synth _ Triangle.distinct Triangle.ne] at hv
    simpa using hv
  have u : (∑ k, if j ∈ Triangle.mask k then (Triangle.coeff 1 k)^2 else 0) =
      (1/4 : ℝ) := by
    have hi := Triangle.influence_formula (by decide : 0 < 1) j
    rw [Triangle.value, influence_synth _ Triangle.distinct] at hi
    simpa using hi
  rw [expansion, influence_synth _ distinct]
  simp only [marked]
  rw [← Fintype.prod_sum g]
  have fac (i : Fin h) :
      (∑ k, g i k) = (3/4 : ℝ) * (if i = r then 1/3 else 1) := by
    by_cases hi : i = r
    · simp only [g, if_pos hi, u]
      norm_num
    · simp [g, hi, l]
  simp only [fac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_ite_eq']
  ring

def peak (hh : 0 < h) : ℝ :=
  univ.sup' ⟨(⟨0,hh⟩, 0, 0), mem_univ _⟩ (influence (value h))

theorem peak_formula (hh : 0 < h) : peak hh = (3/4 : ℝ)^h / 3 := by
  exact Finset.sup'_eq_of_forall _ _ (fun ⟨r,j⟩ _ => influence_formula r j)

def ratio (hh : 0 < h) : ℝ := (2 * (h : ℝ))^2 * peak hh / (variance (value h))^2

theorem ratio_formula (hh : 0 < h) :
    ratio hh = 4 * (h : ℝ)^2 / 3 * (4/3 : ℝ)^h := by
  have hn := (pow_pos (by norm_num : (0:ℝ) < 3/4) h).ne'
  rw [ratio, peak_formula, variance_formula hh,
      show (4/3 : ℝ) = (3/4 : ℝ)⁻¹ by norm_num, inv_pow]
  field_simp
  ring

theorem grows (hh : 0 < h) : ratio hh < ratio (Nat.succ_pos h) := by
  rw [ratio_formula, ratio_formula, pow_succ (4/3 : ℝ) h, Nat.cast_succ]
  have p := pow_pos (by norm_num : (0:ℝ) < 4/3) h
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  linarith [mul_nonneg (sq_nonneg (h : ℝ)) p.le, mul_pos hp p]

theorem floor (hh : 0 < h) : 16/9 ≤ ratio hh := by
  induction h with
  | zero => exact False.elim (Nat.lt_irrefl _ hh)
  | succ h ih =>
    by_cases a : 0 < h
    · exact (ih a).trans (grows a).le
    · have hz : h = 0 := Nat.eq_zero_of_not_pos a
      subst h
      rw [ratio_formula]
      norm_num

end
end OpenRecursion.Math.TriangleHierarchy
