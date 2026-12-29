import OpenRecursionMath.LoopChain
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section

def energy (xs : List X) := ((ringNodes xs).map sq).sum/2
def ratio (xs : List X) := 4*maxSq (ringNodes xs)/(energy xs)^2
def Canonical (xs : List X) := ∀ x ∈ xs, x 0 = 0
def Weakest (xs : List X) (δ : ℝ) :=
  (∃ x ∈ xs, osc x = δ) ∧ ∀ x ∈ xs, δ ≤ osc x

theorem weakest_exists {xs : List X} (h : xs ≠ []) : ∃ δ, Weakest xs δ := by
  classical
  have e : xs.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs h
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨u,h,m⟩ := exists_min_image _ osc e
  exact ⟨osc u,⟨u,List.mem_toFinset.mp h,rfl⟩,fun x hx => m x (List.mem_toFinset.mpr hx)⟩

theorem ring_budget {xs δ} (h : ClosedRing xs) (c : Canonical xs) (d : Weakest xs δ) :
    roots (ringNodes xs) + 3/400*(xs.length:ℝ)*δ ≤ 3*(1+δ) := by
  obtain ⟨⟨x,m,rfl⟩,d⟩ := d
  have z := c x m
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  have o : OpenAt (x::(b++a)) (1+osc x) := cut_cost (reroot h) z
  have s : ∀ u ∈ x::(b++a), osc x ≤ osc u := by
    intro u hu;apply d
    simp only [List.mem_cons,List.mem_append] at hu ⊢
    tauto
  have e := open_budget o (osc_nn x) s
  rw [rotate,show (a ++ x::b).length = (x::(b++a)).length by simp; omega]
  exact e

theorem score_bound {xs B} (v : 0 < energy xs) (h : roots (ringNodes xs) ≤ B) :
    0 < B ∧ 16/B^2 ≤ ratio xs := by
  have m : 2*energy xs ≤ √(maxSq (ringNodes xs))*B := by
    rw [energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (root_sum _).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have p : 0 < B := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (maxSq (ringNodes xs))) bad]
  refine ⟨p,?_⟩
  have q := pow_le_pow_left₀ (by positivity) m 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (maximum_nn _)] at q
  rw [ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem quantitative_ring {xs δ} (h : ClosedRing xs) (c : Canonical xs)
    (d : Weakest xs δ) (v : 0 < energy xs) :
    let B := 3 + 3/400*(400-(xs.length:ℝ))*δ
    0 < B ∧ 16/B^2 ≤ ratio xs := by
  apply score_bound v
  linarith only [ring_budget h c d]

theorem long_ring {xs} (h : ClosedRing xs) (c : Canonical xs) (v : 0 < energy xs)
    (n : 400 ≤ xs.length) :
    16/9 ≤ ratio xs ∧ (400 < xs.length → (∀ x ∈ xs, 0 < osc x) → 16/9 < ratio xs) := by
  obtain ⟨δ,d⟩ := weakest_exists (xs := xs) (by intro e; simp [e] at n)
  obtain ⟨p,q⟩ := quantitative_ring h c d v
  obtain ⟨x,m,rfl⟩ := d.1
  constructor
  · apply le_trans _ q
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have a : (400:ℝ) ≤ xs.length := by exact_mod_cast n
    have b := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (osc_nn x)
    have t : 3 + 3/400*(400-(xs.length:ℝ))*osc x ≤ 3 := by linarith
    linarith [pow_le_pow_left₀ p.le t 2]
  intro j k
  apply lt_of_lt_of_le _ q
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have a : (400:ℝ) < xs.length := by exact_mod_cast j
  have b := mul_neg_of_neg_of_pos (sub_neg.mpr a) (k x m)
  have t : 3 + 3/400*(400-(xs.length:ℝ))*osc x < 3 := by linarith
  linarith [pow_lt_pow_left₀ t p.le (by decide : 2 ≠ 0)]

theorem escape_requires_gap {x xs R δ} (v : 0 < energy (x::xs)) (e : ratio (x::xs) < 16/9)
    (o : OpenAt (x::xs) R) (hn : 0 ≤ δ) (s : ∀ u ∈ x::xs, δ ≤ osc u) :
    1 + ((x::xs).length:ℝ)*δ/400 < R := by
  by_contra! bad
  have m := open_budget o hn s
  have q := (score_bound v (B := 3) (by linarith)).2
  norm_num at q
  linarith
#print axioms long_ring
#print axioms escape_requires_gap
end
end OpenRecursion.Math.Loop
