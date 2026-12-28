import OpenRecursionMath.GluePrice
import OpenRecursionMath.GlueCheck0
import OpenRecursionMath.GlueCheck1
import OpenRecursionMath.GlueCheck2
import OpenRecursionMath.GlueCheck3
import OpenRecursionMath.GlueCheck4
import OpenRecursionMath.GlueCheck5
import OpenRecursionMath.GlueCheck6
import OpenRecursionMath.GlueCheck7
import OpenRecursionMath.GlueCheck8

namespace OpenRecursion.Math.Glue
open Finset
noncomputable section

theorem checked : LocalTest := by
  intro s hs x b hx imp
  by_cases h : s.val < 6
  · exact upgrade0 s hs h hx imp
  by_cases h : s.val < 7
  · exact upgrade1 s (by omega) h hx imp
  by_cases h : s.val < 12
  · exact upgrade2 s (by omega) h hx imp
  by_cases h : s.val < 13
  · exact upgrade3 s (by omega) h hx imp
  by_cases h : s.val < 21
  · exact upgrade4 s (by omega) h hx imp
  by_cases h : s.val < 74
  · exact upgrade5 s (by omega) h hx imp
  by_cases h : s.val < 128
  · exact upgrade6 s (by omega) h hx imp
  by_cases h : s.val < 182
  · exact upgrade7 s (by omega) h hx imp
  exact upgrade8 s (by omega) s.isLt hx imp

theorem transfer {b : X} (h : ∀ v, Known v → ip b (liftZ v) ≤ 3*S)
    {r} (hr : 0 ≤ r) {x} (hx : Budget r x) : ip b x ≤ 3*r := by
  have aux (d : ℝ) (hd : 0 < d) (dr : r ≤ d) : ip b x ≤ 3*d := by
    have hh : ∀ v, Known v → ip b (point v) ≤ 3 := by
      intro v hv
      have e := h v hv
      norm_num [S] at e
      rw [point,ip_mul]; linarith
    have e : Box rows (d⁻¹ • x) := by
      intro a ha
      rw [ip_mul,← div_eq_inv_mul,div_le_iff₀ hd,one_mul]
      exact (hx a ha).trans dr
    have l := domination checked b 3 hh _ e
    rwa [ip_mul,← div_eq_inv_mul,div_le_iff₀ hd] at l
  by_contra! bad
  linarith [aux ((ip b x + 3*r)/6) (by linarith) (by linarith)]

variable {I : Type} [Fintype I] [Nonempty I]
theorem balance (z : I → X) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, Budget (a i) (z i)) (zero : (∑ i, z i 16) = 0) :
    L z + gap * (∑ i, |z i 16|) ≤ 3 * ∑ i, a i := by
  classical
  obtain ⟨b,e,le⟩ := dual z
  let r (i) := if 0 ≤ z i 16 then gap else -gap
  have hr (i) : |r i| ≤ gap := by unfold r; split <;> simp [abs_of_nonneg gap_nn]
  obtain ⟨t,ht⟩ := price le r hr
  have aux (i) : ip (b i) (z i) + gap * |z i 16| ≤ 3 * a i + t * z i 16 := by
    let c := b i + r i • unit 16
    have hc (v) (hv : Known v) : ip (c + (-t) • unit 16) (liftZ v) ≤ 3*S := by
      rw [ip_aff,ip_unit]; unfold c; linarith [ht i v hv]
    have l := transfer hc (ha i) (h i)
    rw [ip_aff,ip_unit] at l
    unfold c at l
    rw [ip_aff,ip_unit] at l
    unfold r at l
    split at l
    · rename_i p; rw [abs_of_nonneg p]; linarith
    · rename_i p; rw [abs_of_neg (lt_of_not_ge p)]; linarith
  have res := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,zero,mul_zero,add_zero] at res
  rwa [← e,eval]

end
end OpenRecursion.Math.Glue
