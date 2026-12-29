import OpenRecursionMath.LoopBound
namespace OpenRecursion.Math.Debt
open Move Loop Finset
noncomputable section

theorem ring_cost {xs δ} (h : ClosedRing xs) (c : Canonical xs) (d : Weakest xs δ) :
    roots (ringNodes xs) + 3/280*(xs.length:ℝ)*δ ≤ 3*(1+δ) := by
  obtain ⟨⟨x,m,rfl⟩,d⟩ := d
  have z := c x m
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  have o : OpenAt (x::(b++a)) (1+osc x) := cut_cost (reroot h) z
  have s : ∀ u ∈ x::(b++a), osc x ≤ osc u := by
    intro u hu;apply d
    simp only [List.mem_cons,List.mem_append] at hu ⊢
    tauto
  have e := open_budget280 o (osc_nn x) s
  rw [rotate,show (a ++ x::b).length = (x::(b++a)).length by simp; omega]
  exact e

theorem quantitative {xs δ} (h : ClosedRing xs) (c : Canonical xs)
    (d : Weakest xs δ) (v : 0 < energy xs) :
    let B := 3 + 3/280*(280-(xs.length:ℝ))*δ
    0 < B ∧ 16/B^2 ≤ ratio xs := by
  apply score_bound v
  linarith only [ring_cost h c d]

theorem short_ring {xs} (h : ClosedRing xs) (c : Canonical xs) (v : 0 < energy xs)
    (n : 280 ≤ xs.length) :
    16/9 ≤ ratio xs ∧ (280 < xs.length → (∀ x ∈ xs, 0 < osc x) → 16/9 < ratio xs) := by
  obtain ⟨δ,d⟩ := weakest_exists (xs := xs) (by intro e; simp [e] at n)
  obtain ⟨p,q⟩ := quantitative h c d v
  obtain ⟨x,m,rfl⟩ := d.1
  constructor
  · apply le_trans _ q
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have a : (280:ℝ) ≤ xs.length := by exact_mod_cast n
    have b := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (osc_nn x)
    have t : 3 + 3/280*(280-(xs.length:ℝ))*osc x ≤ 3 := by linarith
    linarith [pow_le_pow_left₀ p.le t 2]
  intro j k
  apply lt_of_lt_of_le _ q
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have a : (280:ℝ) < xs.length := by exact_mod_cast j
  have b := mul_neg_of_neg_of_pos (sub_neg.mpr a) (k x m)
  have t : 3 + 3/280*(280-(xs.length:ℝ))*osc x < 3 := by linarith
  linarith [pow_lt_pow_left₀ t p.le (by decide : 2 ≠ 0)]

theorem opening_debt {x xs R δ} (v : 0 < energy (x::xs)) (e : ratio (x::xs) < 16/9)
    (o : OpenAt (x::xs) R) (hn : 0 ≤ δ) (s : ∀ u ∈ x::xs, δ ≤ osc u) :
    1 + ((x::xs).length:ℝ)*δ/280 < R := by
  by_contra! bad
  have m := open_budget280 o hn s
  have q := (score_bound v (B := 3) (by linarith)).2
  norm_num at q
  linarith
#print axioms short_ring
#print axioms opening_debt
end
end OpenRecursion.Math.Debt
