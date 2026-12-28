import OpenRecursionMath.GluePaper
namespace OpenRecursion.Math.Glue
open Finset
noncomputable section

/-- The two pages (a+b)u/2 and (a-b)v/2 use opposite sectors. -/
def gateZ (i : Port) : Z := fun j =>
  if j = 1 then 1 else if j = 5 then (if i = 0 then 1 else -1) else 0
def gatePage (i : Port) := (1/2 : ℝ) • liftZ (gateZ i)
def intValue (i : Port) (t : Input) := dot (row t false) (gateZ i)

theorem gate_value (i t) : value (gatePage i) t = (intValue i t : ℝ)/2 := by
  have e := row_spec t false (gatePage i)
  have a : gatePage i 16 = 0 := by simp [gatePage,liftZ,gateZ]
  rw [a,mul_zero,zero_add,show Walsh.sign false = 1 by rfl,one_mul] at e
  unfold value
  rw [← e,gatePage,ip_mul,← dot_cast,intValue]; ring

theorem gate_bounded : Bounded gatePage := by
  have e : ∀ x y : Input, x 0 = y 0 → x 1 = y 1 →
      |intValue 0 x + intValue 1 y| ≤ 2 := by native_decide
  intro t ht
  rw [two,gate_value,gate_value,← add_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
     div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast e _ _ (ht 0 1).1 (ht 0 1).2

theorem gate_width (i : Port) : 1 ≤ max (radius (gatePage i) false) (radius (gatePage i) true) := by
  let b := decide (i = 1)
  let x : Input := fun j => if j = 1 then b else false
  let y : Input := fun j => if j = 1 then b else decide (j = 2)
  have v : ∀ i : Port, intValue i (fun j => if j = 1 then decide (i = 1) else false) = 2 ∧
      intValue i (fun j => if j = 1 then decide (i = 1) else decide (j = 2)) = -2 := by native_decide
  have h1 := (conditional (gatePage i) x).2
  have h2 := (conditional (gatePage i) y).1
  rw [gate_value,show intValue i x = 2 from (v i).1,show side x = b by simp [side,x]] at h1
  rw [gate_value,show intValue i y = -2 from (v i).2,show side y = b by simp [side,y]] at h2
  have h : 1 ≤ radius (gatePage i) b := by
    unfold radius; push_cast at h1 h2; linarith
  cases e : b
  · rw [e] at h; exact h.trans (le_max_left _ _)
  · rw [e] at h; exact h.trans (le_max_right _ _)

theorem gate_L : L gatePage = 2*√2 := by
  have v : ∀ (i : Port) r, squareZ (gateZ i) (inc (site r)) = if r = 0 then 2 else 0 := by
    native_decide
  have h : ∀ (i : Port) k, squareZ (gateZ i) (fan k) = 1 := by native_decide
  have a (i : Port) : P (gatePage i) = (1/2:ℝ)*√2 := by
    rw [gatePage,scale_P (by norm_num)]
    have m (r : Leaf) : √(square (liftZ (gateZ i)) (inc (site r))) =
        if r = 0 then √2 else 0 := by
      rw [square_cast,v]; split <;> simp
    simp [P,m]
  have d (i : Port) : gatePage i 0 = 0 := by simp [gatePage,liftZ,gateZ]
  have c (k) : √(common gatePage k) = √2/2 := by
    have g : common gatePage k = (1/2:ℝ)^2 * 2 := by
      rw [common,two,two,d,d]
      simp only [spoke,gatePage,scale_sq,square_cast,h]; norm_num
    rw [g,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]; ring
  rw [L,two,two,a,a,c,c]; ring

theorem penalty_sharp : (∀ t, |output gatePage t| ≤ 1) ∧ excess gatePage = 1 ∧
    L gatePage + gap * excess gatePage = 3 := by
  have l := deficit gate_bounded
  rw [gate_L] at l
  have lo : 1 ≤ excess gatePage := by
    unfold excess
    apply le_max_of_le_right
    rw [two]; linarith [gate_width 0, gate_width 1]
  have g : 0 < gap := by unfold gap; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hi : excess gatePage ≤ 1 := by
    apply le_of_mul_le_mul_left _ g
    linarith only [l,show gap = 3 - 2*√2 from rfl]
  have eq := le_antisymm hi lo
  exact ⟨(physical _).mpr gate_bounded,eq,by rw [gate_L,eq,gap]; ring⟩

/-- Necessary savings in half-range for an escape, for edge-disjoint
components with additive variance, before any topology restriction. -/
theorem escape_cost {I : Type} [Fintype I] (R V : I → ℝ) {M r : ℝ}
    (m : 0 ≤ M) (v : 0 < ∑ i, V i) (normalized : r ≤ 1)
    (win : 4*M / (∑ i, V i)^2 < 16/9) :
    (∑ i, (3 * R i * √M - 2 * V i)) < 3 * √M * ((∑ i, R i) - r) := by
  rw [div_lt_iff₀ (by positivity)] at win
  have e : 3 * √M < 2 * (∑ i, V i) := by
    nlinarith [Real.sq_sqrt m]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left normalized (Real.sqrt_nonneg M)]

theorem quantitative {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    {x : I → X} (h : ∀ t, |output x t| ≤ 1) (hv : 0 < Walsh.variance (output x)) :
    16/(3 - gap * excess x)^2 ≤ score x := by
  have a := floor_aux hv
  have b := deficit ((physical x).mp h)
  have nn : 0 ≤ L x := by rw [← roots]; exact sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have p : 0 < L x := by
    rcases nn.eq_or_lt with e|e
    · rw [← e] at a; norm_num at a
    exact e
  have t : L x ≤ 3 - gap * excess x := by linarith
  have l := pow_le_pow_left₀ nn t 2
  have sc : 0 ≤ score x := le_trans (by norm_num : (0:ℝ) ≤ 16/9) (no_escape h hv).1
  exact (div_le_iff₀ (pow_pos (p.trans_le t) 2)).mpr
    (a.trans (mul_le_mul_of_nonneg_left l sc))

/-- One nonzero page recovers the Paper I endpoint. -/
def single : Unit → X := fun _ j =>
  if h : j.val < 16 then Six.point (Six.seed 11) ⟨_,h⟩ else 0

theorem endpoint : (∀ t, |output single t| ≤ 1) ∧ score single = 16/9 := by
  have f (i : Unit) : forget (single i) = Six.point (Six.seed 11) := by
    funext j
    exact dif_pos j.isLt
  have h (i : Unit) (r : Site) : square (single i) (inc r) = 1/4 := by
    rw [local_mass,f]
    exact (Six.tri (Six.Orbit.root (s := 11))).2.2 r
  have e (r : Node Unit) : Walsh.influence (output single) r = 1/4 := by
    rcases r with k|⟨i,r⟩
    · rw [port_load,common]
      simpa using (terminal_mass (single ()) k).symm.trans (h () (terminal k))
    rw [leaf_load,h]
  have peak_eq : peak single = 1/4 := sup'_eq_of_forall _ _ (fun r _ => e r)
  have v := total single
  simp_rw [e] at v
  norm_num [Node,Port,Leaf] at v
  have ve : Walsh.variance (output single) = 3/4 := by linarith
  refine ⟨(physical single).mpr ?_,by rw [score,peak_eq,ve]; norm_num⟩
  intro t _
  simpa [value,f] using (abs_le.mpr (Six.sharp_example.1 (t ())))

#print axioms endpoint
#print axioms quantitative
#print axioms penalty_sharp
#print axioms escape_cost
end
end OpenRecursion.Math.Glue
