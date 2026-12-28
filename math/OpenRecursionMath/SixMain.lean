import OpenRecursionMath.SixPhysical

namespace OpenRecursion.Math.Six
open Walsh

def LocalTest := ∀ (s : Seed) (x b : X), Box rows x → ip b (point (seed s)) < ip b x →
  ∃ k, ip b (point (seed s)) < ip b (point (dest k))

theorem improve (test : LocalTest) {v} (h : Known v) {x b} (hx : Box rows x)
    (imp : ip b (point v) < ip b x) : ∃ u, Known u ∧ ip b (point v) < ip b (point u) := by
  obtain ⟨s,h⟩ := h
  induction h generalizing x b with
  | root =>
    obtain ⟨k,e⟩ := test s x b hx imp
    exact ⟨_,dest_mem k,e⟩
  | @act v h g ih =>
    rw [point_step,← exchange] at imp
    obtain ⟨u,⟨r,hu⟩,t⟩ := ih (b := turn g b) (box_turn g hx) (by rwa [ip_turn])
    refine ⟨_,⟨r,.act hu g⟩,?_⟩
    rwa [point_step,point_step,← exchange,← exchange g b (point u)]

theorem coverage (test : LocalTest) : MaxPrinciple := by
  intro x hx b
  obtain ⟨v,hv,e⟩ := maximal b
  refine ⟨v,hv,le_of_not_gt fun t => ?_⟩
  obtain ⟨u,hu,l⟩ := improve test hv hx t
  exact (not_lt_of_ge (e u hu)) l

theorem lower (p : MaxPrinciple) {x} (h : Bounded x) (hv : 0 < variance (value x)) :
    16/9 ≤ score x := by
  have a := score_aux x hv
  have b := root_bound p ((bounded_iff x).mp h)
  have c : 0 ≤ score x := by
    by_contra! t
    linarith [mul_nonpos_of_nonpos_of_nonneg t.le (sq_nonneg (L x))]
  have d : L x ^ 2 ≤ 9 := by nlinarith [L_nn x]
  linarith [mul_le_mul_of_nonneg_left d c]

theorem classify (p : MaxPrinciple) {x} (h : Bounded x) (hv : 0 < variance (value x)) :
    score x = 16/9 ↔ Tight x := by
  refine ⟨fun e => ?_, fun t => (attain t).2.2.2⟩
  have a := score_aux x hv
  rw [e] at a
  have b := (bounded_iff x).mp h
  apply (root_eq p b).mp
  nlinarith [root_bound p b,L_nn x]

theorem near (p : MaxPrinciple) {x} (h : Bounded x) (hv : 0 < variance (value x))
    {ε : ℝ} (he : 0 ≤ ε) (hs : score x ≤ 16/9 * (1+ε)) :
    ∃ y, Tight y ∧ len (x-y) ≤ 36 * (1 - 1/√(1+ε)) := by
  have a := (score_aux x hv).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg (L x)))
  have t : 3 ≤ √(1+ε) * L x := by
    have d : 9 ≤ (√(1+ε) * L x)^2 := by
      rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 1+ε)]
      linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1+ε)) (L_nn x)]
  have l : 3/√(1+ε) ≤ L x := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  obtain ⟨y,hy,e⟩ := stability p ((bounded_iff _).mp h)
  refine ⟨y,hy,e.trans ?_⟩
  rw [div_eq_mul_inv] at l
  rw [one_div]
  linarith

end OpenRecursion.Math.Six
