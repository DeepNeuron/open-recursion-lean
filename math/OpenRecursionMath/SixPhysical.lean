import OpenRecursionMath.SixStability

namespace OpenRecursion.Math.Six
open Finset Walsh Coherence

def edges (j : Col) : Finset Site := if j = 15 then ∅ else {(pair j).1,(pair j).2}
theorem distinct : Function.Injective edges := by
  have h : ∀ j k, edges j = edges k → j = k := by native_decide
  exact fun _ _ => h _ _

noncomputable section
def value (x : X) := synth (fun j => chi (edges j)) x
def Bounded (x : X) := ∀ t, -1 ≤ value x t ∧ value x t ≤ 1
def peak (x : X) := univ.sup' ⟨(0 : Site),mem_univ _⟩ (influence (value x))
def score (x : X) := 4 * peak x / variance (value x)^2

theorem eval_row (x : X) (t : Cube Site) (b : Bool) :
    ip (liftZ (row t b)) x = sign b * value x t := by
  unfold ip value synth
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : j = 15
  · subst j
    have m : pair 15 = (0,0) := by native_decide
    cases b <;> cases z : t 0 <;> simp [liftZ,row,m,sign,edges,chi,z]
  have d : ∀ j, j ≠ 15 → (pair j).1 ≠ (pair j).2 := by native_decide
  simp only [edges,if_neg e,chi,prod_insert (by simpa using d j e :
    (pair j).1 ∉ ({(pair j).2} : Finset Site)),prod_singleton,liftZ,row]
  cases b <;> cases t (pair j).1 <;> cases t (pair j).2 <;> simp [sign]

theorem bounded_iff (x : X) : Bounded x ↔ Box rows x := by
  constructor
  · intro h a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    rw [eval_row]
    generalize (fun i : Site => i.val ≠ 0 && k.val.testBit i.val) = t
    have ht := h t
    cases k.val.testBit 0 <;> simp [sign] <;> linarith
  · intro h t
    have mem : ∀ t : Cube Site, ∀ b, row t b ∈ rows := by native_decide
    have a := h _ (mem t false)
    have b := h _ (mem t true)
    rw [eval_row] at a b
    simp [sign] at a b
    exact ⟨by linarith,a⟩

theorem true_mass (x : X) (i : Site) : influence (value x) i = mass x i := by
  have m : ∀ i j, i ∈ edges j ↔ inc i j = true := by native_decide
  rw [value,influence_synth x distinct]
  simp only [mass,m]

theorem true_mean (x : X) : mean (value x) = x 15 := by
  have m (j : Col) : mean (chi (edges j)) = if j = 15 then 1 else 0 := by
    have e : edges j = edges 15 ↔ j = 15 := distinct.eq_iff
    have h := orthogonal (edges j) (edges 15)
    simp only [e] at h
    simpa only [show edges 15 = ∅ from by simp [edges],chi,prod_empty,mul_one] using h
  unfold mean value synth
  simp only [mul_sum]
  rw [sum_comm]
  have t (j : Col) : (∑ a : Cube Site, (Fintype.card (Cube Site) : ℝ)⁻¹ *
      (x j * chi (edges j) a)) = x j * mean (chi (edges j)) := by
    rw [mean,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [t,m]
  simp

theorem true_variance (x : X) : variance (value x) = V x := by
  rw [variance,true_mean,value,energy x distinct]
  simp only [V,ip,sq]

theorem max_le (x : X) (i : Site) : mass x i ≤ peak x := by
  rw [← true_mass]
  exact le_sup' (influence (value x)) (mem_univ i)

theorem score_aux (x : X) (hv : 0 < variance (value x)) :
    16 ≤ score x * L x ^ 2 := by
  rw [true_variance] at hv
  have hp := (mass_nn x 0).trans (max_le x 0)
  have a : 2 * V x ≤ √(peak x) * L x := by
    rw [← total,L,mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (max_le x i))
      (Real.sqrt_nonneg (mass x i))
    rwa [← sq,Real.sq_sqrt (mass_nn x i)] at h
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow, mul_pow,Real.sq_sqrt hp] at b
  rw [score,true_variance,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem attain {x} (h : Tight x) :
    Bounded x ∧ variance (value x) = 3/4 ∧ peak x = 1/4 ∧ score x = 16/9 := by
  obtain ⟨v,h,rfl⟩ := h
  have var : variance (value (point v)) = 3/4 := by
    rw [true_variance,V,(tri h).1,(tri h).2.1]; norm_num
  have top : peak (point v) = 1/4 :=
    sup'_eq_of_forall _ _ (fun i _ => (true_mass _ i).trans ((tri h).2.2 i))
  exact ⟨(bounded_iff _).mpr (box_mem h),var,top,by rw [score,top,var]; norm_num⟩

end
end OpenRecursion.Math.Six
