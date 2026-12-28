import OpenRecursionMath.Interference
import Mathlib.Combinatorics.Hall.Finite

/-! A finite matching argument for weighted directed cuts. -/
namespace OpenRecursion.Math.SurfaceMatching
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
private lemma matching (x : ι → ι → ℝ) (r : ℝ) (hr : 0 < r)
    (nn : ∀ i j, 0 ≤ x i j) (row : ∀ i, ∑ j, x i j = r) (col : ∀ j, ∑ i, x i j = r) :
    ∃ p : ι ≃ ι, ∀ i, 0 < x i (p i) := by
  let t := fun i => univ.filter fun j => 0 < x i j
  have cond (s : Finset ι) : s.card ≤ (s.biUnion t).card := by
    have h (i : ι) (hi : i ∈ s) : ∑ j ∈ s.biUnion t, x i j = r := by
      rw [← row i]
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      exact le_antisymm (le_of_not_gt fun e => hj
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩)) (nn i j)
    have e : (s.card : ℝ) * r ≤ ((s.biUnion t).card : ℝ) * r := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, x i j := by
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, x i j := sum_comm
        _ ≤ ∑ _ ∈ s.biUnion t, r := by
          refine sum_le_sum fun j _ => ?_
          rw [← col j]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn i j
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    exact_mod_cast (le_of_mul_le_mul_right e hr)
  obtain ⟨p,hp,h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp cond
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),
    fun i => (mem_filter.mp (h i)).2⟩

private def supp (x : ι → ι → ℝ) := univ.filter fun t : ι × ι => 0 < x t.1 t.2

/-- The score of any scaled doubly stochastic matrix is bounded by a
permutation score. Peel a supported matching and recurse on the support. -/
private theorem assignment [Nonempty ι] (c : ι → ι → ℝ) (B : ℝ)
    (cap : ∀ p : ι ≃ ι, ∑ i, c i (p i) ≤ B)
    (x : ι → ι → ℝ) (r : ℝ) (nn : ∀ i j, 0 ≤ x i j)
    (row : ∀ i, ∑ j, x i j = r) (col : ∀ j, ∑ i, x i j = r) :
    ∑ i, ∑ j, x i j * c i j ≤ r * B := by
  by_cases hr : 0 < r
  · obtain ⟨p,hp⟩ := matching x r hr nn row col
    obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => x i (p i)) univ_nonempty
    let a := x k (p k)
    have ha : 0 < a := hp k
    let y := fun i j => x i j - if p i = j then a else 0
    have hy (i j : ι) : 0 ≤ y i j := by
      unfold y
      split
      · next e => subst j; exact sub_nonneg.mpr (hk i (mem_univ _))
      · simpa using nn i j
    have yr (i : ι) : ∑ j, y i j = r-a := by simp [y, sum_sub_distrib, row]
    have yc (j : ι) : ∑ i, y i j = r-a := by
      simp [y, sum_sub_distrib, col, Equiv.apply_eq_iff_eq_symm_apply]
    have lt : (supp y).card < (supp x).card := by
      apply card_lt_card
      constructor
      · intro t ht
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ht).2 ?_⟩
        exact sub_le_self _ (by split <;> linarith only [ha])
      · intro sub
        have he : (k,p k) ∈ supp x := mem_filter.mpr ⟨mem_univ _,ha⟩
        have := sub he
        simp [supp,y,a] at this
    have ih := assignment c B cap y (r-a) hy yr yc
    have eq (i : ι) : ∑ j, y i j * c i j = (∑ j, x i j * c i j) - a * c i (p i) := by
      simp [y, sub_mul, sum_sub_distrib, ite_mul]
    simp_rw [eq, sum_sub_distrib, ← mul_sum] at ih
    linarith only [ih,mul_le_mul_of_nonneg_left (cap p) ha.le]
  · have zero (i j : ι) : x i j = 0 :=
      le_antisymm ((single_le_sum (f := x i) (fun l _ => nn i l) (mem_univ j)).trans
        ((row i).le.trans (le_of_not_gt hr))) (nn i j)
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := row i
    simp [zero] at h
    simp [zero,← h]
termination_by (supp x).card
decreasing_by exact lt


theorem fractional [Nonempty ι] (w : ι → ι → ℝ) (B : ℝ)
    (nn : ∀ i j, 0 ≤ w i j) (rows : ∀ i, ∑ j, w i j ≤ 1) (cols : ∀ j, ∑ i, w i j ≤ 1)
    (cap : ∀ p : ι ≃ ι, ∑ i, w i (p i) ≤ B) :
    ∑ i, ∑ j, w i j ^ 2 ≤ B := by
  let a := fun i => 1 - ∑ j, w i j
  let b := fun j => 1 - ∑ i, w i j
  have ha (i : ι) : 0 ≤ a i := sub_nonneg.mpr (rows i)
  have hb (j : ι) : 0 ≤ b j := sub_nonneg.mpr (cols j)
  let t := ∑ i, a i
  have ht : ∑ j, b j = t := by
    unfold b t a
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm (f := fun j i => w i j)]
  have tn : 0 ≤ t := sum_nonneg fun i _ => ha i
  let x := fun i j => w i j + a i * b j / t
  have le (i j : ι) : w i j ≤ x i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (ha i) (hb j)) tn)
  have cancel (u : ℝ) (h : u ≤ t) (g : 0 ≤ u) : u*t*t⁻¹ = u := by
    by_cases z : t = 0
    · rw [z] at h
      rw [le_antisymm h g]; simp
    · rw [mul_assoc, mul_inv_cancel₀ z, mul_one]
  have row (i : ι) : ∑ j, x i j = 1 := by
    simp only [x, div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum, ht]
    rw [cancel _ (single_le_sum (f := a) (fun k _ => ha k) (mem_univ i)) (ha i)]
    unfold a; ring
  have col (j : ι) : ∑ i, x i j = 1 := by
    have h := single_le_sum (f := b) (fun k _ => hb k) (mem_univ j)
    rw [ht] at h
    simp only [x, div_eq_mul_inv, sum_add_distrib, ← sum_mul]
    change (∑ i, w i j) + t * b j * t⁻¹ = 1
    rw [mul_comm t, cancel _ h (hb j)]
    unfold b; ring
  have u := assignment w B cap x 1 (fun i j => (nn i j).trans (le i j)) row col
  rw [one_mul] at u
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) u
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le i j) (nn i j)

abbrev V := Fin 4

def load (w : V → V → ℝ) (i : V) := ∑ j, (w i j ^ 2 + w j i ^ 2)
def energy (w : V → V → ℝ) := ∑ i, ∑ j, w i j ^ 2

private lemma four (f : V → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (univ : Finset V) = {0,1,2,3} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring


def apart (i j k l : V) : Prop := i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
instance (i j k l : V) : Decidable (apart i j k l) := by unfold apart; infer_instance

private lemma pairing (p : V ≃ V) (h : ¬ ∃ i, p i = i) :
    (apart 0 (p 0) 1 (p 1) ∧ apart 2 (p 2) 3 (p 3)) ∨
    (apart 0 (p 0) 2 (p 2) ∧ apart 1 (p 1) 3 (p 3)) ∨
    (apart 0 (p 0) 3 (p 3) ∧ apart 1 (p 1) 2 (p 2)) := by
  have tab : ∀ a b c d : V, a ≠ 0 → b ≠ 1 → c ≠ 2 → d ≠ 3 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (apart 0 a 1 b ∧ apart 2 c 3 d) ∨ (apart 0 a 2 c ∧ apart 1 b 3 d) ∨
      (apart 0 a 3 d ∧ apart 1 b 2 c) := by decide
  have ne (i : V) : p i ≠ i := fun e => h ⟨i,e⟩
  exact tab _ _ _ _ (ne 0) (ne 1) (ne 2) (ne 3)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))

private lemma fixed (w : V → V → ℝ) (D : ℝ) (cap : ∀ i, load w i ≤ D)
    (diag : ∀ i, w i i = 0) (p : V ≃ V) (k : V) (hk : p k = k) :
    2 * (∑ i, w i (p i))^2 + 3 * load w k ≤ 9 * D := by
  let s := univ.erase k
  have card : s.card = 3 := by simp [s, V, card_erase_of_mem]
  have drop (f : V → ℝ) (h : f k = 0) : ∑ i ∈ s, f i = ∑ i, f i := by
    simpa only [s,h,add_zero] using sum_erase_add _ f (mem_univ k)
  have hs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => w i (p i))
  simp only [one_mul,one_pow,sum_const,card,nsmul_eq_mul] at hs
  rw [drop _ (by rw [hk,diag]),drop _ (by rw [hk,diag]; norm_num)] at hs
  have sk : p.symm k = k := p.symm_apply_eq.mpr hk.symm
  have pair (f : V → ℝ) (i : V) (ne : i ≠ k) :
      f i ^ 2 + f k ^ 2 ≤ ∑ j, f j ^ 2 := by
    rw [← sum_pair (f := fun j => f j ^ 2) ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have t (i : V) (hi : i ∈ s) :
      (w i (p i)^2 + w (p.symm i) i ^ 2) + (w k i ^ 2 + w i k ^ 2) ≤ D := by
    have ne := (mem_erase.mp hi).1
    have a := pair (w i) (p i) (fun e => ne (p.injective (e.trans hk.symm)))
    have b := pair (fun j => w j i) (p.symm i) (fun e => ne (p.symm.injective (e.trans sk.symm)))
    have c := cap i
    rw [load,sum_add_distrib] at c
    linarith only [a,b,c]
  have u := sum_le_sum t
  rw [sum_add_distrib,sum_add_distrib,drop _ (by rw [hk,diag]; norm_num),
    drop _ (by rw [sk,diag]; norm_num),drop _ (by rw [diag]; norm_num),
    sum_const,card,nsmul_eq_mul] at u
  unfold load
  have re := Equiv.sum_comp p (fun i => w (p.symm i) i ^ 2)
  simp only [Equiv.symm_apply_apply] at re
  rw [← re] at u
  norm_num at u hs
  linarith

/-- A real-amplitude tetrahedral bound from necessary cut budgets. -/
theorem tetra (w : V → V → ℝ) (D : ℝ) (cap : ∀ i, load w i ≤ D)
    (nn : ∀ i j, 0 ≤ w i j) (diag : ∀ i, w i i = 0)
    (rows : ∀ i, ∑ j, w i j ≤ 1) (cols : ∀ j, ∑ i, w i j ≤ 1)
    (disj : ∀ i j k l, apart i j k l → w i j + w k l ≤ 1)
    (pos : 0 < energy w) :
    2 * (energy w)^2 ≤ 8*D ∨
      ∃ k, 2 * (energy w)^2 + 3 * load w k ≤ 9 * D := by
  by_cases low : energy w ≤ 2
  · left
    have h := sum_le_sum (s := univ) (fun i _ => cap i)
    simp only [load,sum_add_distrib,sum_const,card_univ,V,Fintype.card_fin,nsmul_eq_mul] at h
    rw [sum_comm (f := fun i j => w j i ^ 2)] at h
    change energy w + energy w ≤ (↑(4:ℕ) : ℝ) * D at h
    norm_num at h
    linarith only [h,pos,mul_nonneg pos.le (sub_nonneg.mpr low)]
  · letI : Fintype (V ≃ V) := Fintype.ofInjective (fun p : V ≃ V => (p : V → V)) (fun _ _ e => Equiv.ext (congrFun e))
    obtain ⟨p,_,maxp⟩ := exists_max_image univ (fun p : V ≃ V => ∑ i, w i (p i)) univ_nonempty
    have big : energy w ≤ ∑ i, w i (p i) := fractional w _ nn rows cols (fun q => maxp q (mem_univ _))
    by_cases fix : ∃ i, p i = i
    · obtain ⟨k,hk⟩ := fix
      refine Or.inr ⟨k,?_⟩
      linarith only [fixed w D cap diag p k hk, pow_le_pow_left₀ pos.le big 2]
    · rw [four] at big
      rcases pairing p fix with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
        linarith only [big,low,disj _ _ _ _ a,disj _ _ _ _ b]


def UnitSigns (x : V → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- The plus channel is selected on A and the minus channel on its
complement. x and y provide the independent first signs on the two sides. -/
def Box (w : V → V → ℝ) : Prop :=
  ∀ (A : Finset V) (x y : V → ℝ), UnitSigns x → UnitSigns y →
    (∑ i ∈ A, ∑ j ∈ Aᶜ, x i * y j * w i j) ≤ 1

def mag (w : V → V → ℝ) (i j : V) := |w i j|
private def sgn (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

private lemma unit (v : ℝ) : sgn v = 1 ∨ sgn v = -1 := by
  unfold sgn; split <;> simp

private lemma positive (v : ℝ) : sgn v * v = |v| := by
  unfold sgn
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

private lemma budgets (w : V → V → ℝ) (box : Box w) (diag : ∀ i, w i i = 0) :
    (∀ i, ∑ j, mag w i j ≤ 1) ∧ (∀ j, ∑ i, mag w i j ≤ 1) := by
  have ones : UnitSigns (fun _ => 1) := fun _ => .inl rfl
  have comp (i : V) : ({i} : Finset V)ᶜ = univ.erase i := by ext; simp
  constructor
  · intro i
    have t := box {i} _ (fun j => sgn (w i j)) ones (fun j => unit _)
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [comp, sum_singleton, one_mul, positive] at t
    simpa [mag, diag] using t
  · intro j
    have t := box ({j} : Finset V)ᶜ (fun i => sgn (w i j)) _ (fun i => unit _) ones
    rw [← sum_erase_add _ _ (mem_univ j)]
    rw [compl_compl,comp] at t
    simp only [sum_singleton, mul_one, positive] at t
    simpa [mag,diag] using t

private lemma two_arcs (w : V → V → ℝ) (box : Box w) (diag : ∀ i, w i i = 0)
    (i j k l : V) (a : apart i j k l) : mag w i j + mag w k l ≤ 1 := by
  have row := (budgets w box diag).1
  have one (u v : V) : mag w u v ≤ 1 :=
    (single_le_sum (f := mag w u) (fun _ _ => abs_nonneg _) (mem_univ v)).trans (row u)
  by_cases e : i = j
  · subst j; simpa [mag,diag] using one k l
  by_cases f : k = l
  · subst l; simpa [mag,diag] using one i j
  have tab : ∀ i j k l : V, i ≠ j → k ≠ l → apart i j k l →
      ({i,k} : Finset V)ᶜ = {j,l} := by decide
  let x := fun u : V => if u = i then sgn (w i j) else sgn (w k l)
  let z := fun u : V => if u = i then sgn (w i j) else -sgn (w k l)
  let y := fun u : V => if u = j then (1:ℝ) else -1
  have xx : UnitSigns x := by intro u; unfold x; split <;> exact unit _
  have zz : UnitSigns z := by
    intro u; unfold z; split
    · exact unit _
    · rcases unit (w k l) with h | h <;> simp [h]
  have yy : UnitSigns y := by intro u; unfold y; split <;> simp
  have h := box {i,k} x (fun _ => 1) xx (fun _ => .inl rfl)
  have g := box {i,k} z y zz yy
  simp only [tab i j k l e f a, sum_pair a.1, sum_pair a.2.2.2,x,y,z,
    if_true, if_neg a.1.symm, if_neg a.2.2.2.symm, mul_one, mul_neg, neg_mul,
    neg_neg, positive] at h g
  unfold mag
  linarith

/-- Arbitrary signed amplitudes on the twelve directed channels.
The companion note derives V = energy/4 and M = max load/8. -/
theorem tetra_cut (w : V → V → ℝ) (box : Box w) (diag : ∀ i, w i i = 0)
    (D : ℝ) (cap : ∀ i, load (mag w) i ≤ D) (pos : 0 < energy (mag w)) :
    16/9 ≤ 8*D / (energy (mag w))^2 ∧
      (8*D / (energy (mag w))^2 = 16/9 → ∃ k, load (mag w) k = 0) := by
  have t := tetra (mag w) D cap (fun _ _ => abs_nonneg _) (by simp [mag,diag])
    (budgets w box diag).1 (budgets w box diag).2 (two_arcs w box diag) pos
  have hp := pow_pos pos 2
  rcases t with h | ⟨k,h⟩
  · have lt : 16/9 < 8*D / (energy (mag w))^2 :=
      (lt_div_iff₀ hp).mpr (by linarith)
    exact ⟨lt.le,fun e => False.elim (lt.ne e.symm)⟩
  · have hn : 0 ≤ load (mag w) k :=
      sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨(le_div_iff₀ hp).mpr (by linarith),fun e => ⟨k,?_⟩⟩
    rw [div_eq_iff hp.ne'] at e
    linarith


omit [DecidableEq ι] in
/-- Symmetric directed weights split into two disjoint physical layers,
even when the face network is connected. -/
theorem symmetric_split (w : ι → ι → ℝ) (sym : ∀ i j, w i j = w j i)
    (x y : ι → ℝ) :
    (∑ i, ∑ j, w i j * Triangle.plus (x i) (y i) * Triangle.minus (x j) (y j)) =
    ((∑ i, ∑ j, w i j * x i * x j) - (∑ i, ∑ j, w i j * y i * y j)) / 4 := by
  have cross : (∑ i, ∑ j, w i j * x i * y j) = ∑ i, ∑ j, w i j * y i * x j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sym j i]; ring
  have term (i j : ι) : w i j * Triangle.plus (x i) (y i) * Triangle.minus (x j) (y j) =
      (w i j * x i * x j - w i j * y i * y j +
        w i j * y i * x j - w i j * x i * y j) * (1/4) := by
    unfold Triangle.plus Triangle.minus
    ring
  simp only [term, ← sum_mul, sum_sub_distrib, sum_add_distrib]
  rw [cross]
  ring


omit [DecidableEq ι] in
/-- On a fixed cut, keep the signs and perturb all magnitudes inside
[7/8,1]. A unit-sign witness can lose at most 1/8 per positive term. -/
theorem robust_cut (s a : ι → ℝ) (unit : ∀ i, s i = 1 ∨ s i = -1)
    (band : ∀ i, 7/8 ≤ a i ∧ a i ≤ 1) :
    (15 * (∑ i, s i) - Fintype.card ι) / 16 ≤ ∑ i, s i * a i := by
  have t (i : ι) : 15 * s i - 1 ≤ 16 * (s i * a i) := by
    rcases unit i with e | e <;> rw [e] <;> linarith [band i]
  have u := sum_le_sum (s := univ) (fun i _ => t i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at u
  linarith

/-- Scalar step for the three 12-site meshes. The written cut certificate
provides a signed sum h on C active arcs. The radius after perturbation
satisfies the lower bound from robust_cut. -/
theorem twelve_site_gap (S D R h C : ℝ) (pos : 0 < S) (loadBound : S ≤ 6*D)
    (witness : (15*h-C)/16 ≤ R)
    (cases : (S ≤ 60 ∧ 11 ≤ h ∧ C = 19) ∨ (S ≤ 72 ∧ 12 ≤ h ∧ C = 22)) :
    16/9 < 8*D*R^2/S^2 := by
  apply (lt_div_iff₀ (pow_pos pos 2)).mpr
  have dn : 0 < D := by linarith
  rcases cases with ⟨cap,hr,eq⟩ | ⟨cap,hr,eq⟩
  · have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 73/8)
      (by linarith : 73/8 ≤ R) 2
    linarith only [pos,loadBound,mul_le_mul_of_nonneg_left t dn.le,
      mul_le_mul_of_nonneg_left cap pos.le]
  · have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 79/8)
      (by linarith : 79/8 ≤ R) 2
    linarith only [pos,loadBound,mul_le_mul_of_nonneg_left t dn.le,
      mul_le_mul_of_nonneg_left cap pos.le]

end
end OpenRecursion.Math.SurfaceMatching
