import OpenRecursionMath.MovePath
namespace OpenRecursion.Math.Move
noncomputable section
def first : Path → X
  | .last x | .more x _ => x

/-- Each physical site occurs once. A repeated shared edge is summed
before squaring. The remaining edges at a glued site are disjoint. -/
def body : Path → List Port
  | .last x => [port x 4, port x 5, port x 2, port x 3]
  | .more x l => port x 4 :: port x 5 ::
      join (port x 2) (port (first l) 0) :: join (port x 3) (port (first l) 1) :: body l
def nodes (l : Path) := port (first l) 0 :: port (first l) 1 :: body l
def roots (r : List Port) := (r.map fun p => √(sq p)).sum
def strain : Path → ℝ
  | .last _ => 0
  | .more _ l => |tiltOf (radius l)| + strain l
theorem strain_nn (l) : 0 ≤ strain l := by
  induction l with
  | last x => exact le_rfl
  | more _ _ ih => exact add_nonneg (abs_nonneg _) ih

theorem propagate (l : Path) {c a p r} (h : Limit l c a p r) (w v : Weight) :
    fee w (shift (port (first l) 0) a) p + fee v (shift (port (first l) 1) a) p +
      roots (body l) + strain l/10 ≤ 3*r := by
  induction l generalizing c a p r w v with
  | last x =>
    have e : Envelope x c a 0 p 0 r := by
      intro t
      have d := h (left t) (value x t) (by rw [outputs]; exact Finset.mem_image.mpr ⟨t,by simp [choices],rfl⟩)
      simpa using d
    obtain ⟨y,hy⟩ := weights (port x 2)
    obtain ⟨z,hz⟩ := weights (port x 3)
    have m := page e w v y z
    simp only [shift_zero] at m
    simp [first,body,roots,strain];linarith
  | more x l ih =>
    let b := tiltOf (center l)
    let q := tiltOf (radius l)
    obtain ⟨y,j,hj⟩ := settle (shift (port x 2) b) (shift (port (first l) 0) (-b)) (-q)
    obtain ⟨z,k,hk⟩ := settle (shift (port x 3) b) (shift (port (first l) 1) (-b)) (-q)
    rw [join_shift,abs_neg,neg_neg] at hj hk
    have d := ih (summary l) j k
    have e := page (head_box h) w v y z
    simp only [b,q] at hj hk
    simp only [first,body,strain,roots,List.map_cons,List.sum_cons] at d hj hk ⊢
    linarith only [d,e,hj,hk]

theorem obstruction {l} (h : Bounded l) : roots (nodes l) + strain l/10 ≤ 3 := by
  have e : Limit l 0 0 0 1 := by
    intro s y hy
    have u : Attain l false s y := (exact_outputs _ _ _ _).mp (by simpa using hy)
    simpa using h _ _ _ u
  obtain ⟨w,hw⟩ := weights (port (first l) 0)
  obtain ⟨v,hv⟩ := weights (port (first l) 1)
  have t := propagate l e w v
  simp only [shift_zero,roots,nodes,List.map_cons,List.sum_cons] at t ⊢
  linarith

-- Quadratic Fourier normalization. V is half the sum of all site loads.
def maxSq : List Port → ℝ
  | [] => 0
  | p::ps => max (sq p) (maxSq ps)
def V (l : Path) := ((nodes l).map sq).sum/2
def score (l : Path) := 4*maxSq (nodes l)/(V l)^2

theorem maximum_nn (ps) : 0 ≤ maxSq ps := by
  cases ps with
  | nil => exact le_rfl
  | cons p ps => exact (sq_nn p).trans (le_max_left _ _)

theorem root_sum (ps) : (ps.map sq).sum ≤ √(maxSq ps) * roots ps := by
  induction ps with
  | nil => simp [roots]
  | cons p ps ih =>
    have a := Real.sqrt_le_sqrt (le_max_left (sq p) (maxSq ps))
    have b := Real.sqrt_le_sqrt (le_max_right (sq p) (maxSq ps))
    have d := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg (sq p))
    rw [← pow_two,Real.sq_sqrt (sq_nn p)] at d
    have e := ih.trans (mul_le_mul_of_nonneg_right b (show 0 ≤ roots ps by
      apply List.sum_nonneg; intro r hr
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr;exact Real.sqrt_nonneg _))
    rw [List.map_cons,List.sum_cons,maxSq,show roots (p::ps) = √(sq p) + roots ps by simp [roots],mul_add]
    exact add_le_add d e

theorem quantitative {l} (h : Bounded l) (v : 0 < V l) :
    0 < 3 - strain l/10 ∧ 16/(3 - strain l/10)^2 ≤ score l := by
  have m : 2*V l ≤ √(maxSq (nodes l))*(3-strain l/10) := by
    rw [V,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (root_sum _).trans (mul_le_mul_of_nonneg_left (by linarith [obstruction h]) (Real.sqrt_nonneg _))
  have p : 0 < 3-strain l/10 := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (maxSq (nodes l))) bad]
  refine ⟨p,?_⟩
  have q := pow_le_pow_left₀ (by positivity) m 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (maximum_nn _)] at q
  rw [score,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem no_escape {l} (h : Bounded l) (v : 0 < V l) :
    16/9 ≤ score l ∧ (0 < strain l → 16/9 < score l) := by
  obtain ⟨p,q⟩ := quantitative h v
  constructor
  · apply le_trans _ q
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [strain_nn l]
  intro t
  apply lt_of_lt_of_le _ q
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

#print axioms no_escape
end
end OpenRecursion.Math.Move
