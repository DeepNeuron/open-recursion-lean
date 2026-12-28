import OpenRecursionMath.SixMain
import OpenRecursionMath.SixSharpness
import OpenRecursionMath.SixCheckA
import OpenRecursionMath.SixCheckB
import OpenRecursionMath.SixCheckC
import OpenRecursionMath.SixCheckD

/-! Paper I. The theorem statements have no enumeration or coverage premise.
Finite certificate checks use native_decide. See research/paper-one. -/
namespace OpenRecursion.Math.Six
open Walsh

theorem local_checks : LocalTest := by
  intro s x b hx imp
  fin_cases s
  · exact upgrade0 hx imp
  · exact upgrade1 hx imp
  · exact upgrade2 hx imp
  · exact upgrade3 hx imp
  · exact upgrade4 hx imp
  · exact upgrade5 hx imp
  · exact upgrade6 hx imp
  · exact upgrade7 hx imp
  · exact upgrade8 hx imp
  · exact upgrade9 hx imp
  · exact upgrade10 hx imp
  · exact upgrade11 hx imp
  · exact upgrade12 hx imp
  · exact upgrade13 hx imp
  · exact upgrade14 hx imp
  · exact upgrade15 hx imp
  · exact upgrade16 hx imp
  · exact upgrade17 hx imp
  · exact upgrade18 hx imp
  · exact upgrade19 hx imp
  · exact upgrade20 hx imp
  · exact upgrade21 hx imp
  · exact upgrade22 hx imp
  · exact upgrade23 hx imp
  · exact upgrade24 hx imp
  · exact upgrade25 hx imp

theorem support : MaxPrinciple := coverage local_checks

theorem sum_roots {x} (h : Bounded x) :
    (∑ i, √(influence (value x) i)) ≤ 3 := by
  simp_rw [true_mass]
  exact root_bound support ((bounded_iff x).mp h)

theorem bound {x} (h : Bounded x) (hv : 0 < variance (value x)) : 16/9 ≤ score x :=
  lower support h hv

theorem equality {x} (h : Bounded x) (hv : 0 < variance (value x)) :
    score x = 16/9 ↔ Tight x := classify support h hv

theorem root_equality {x} (h : Bounded x) : L x = 3 ↔ Tight x :=
  root_eq support ((bounded_iff x).mp h)

theorem stable {x} (h : Bounded x) : ∃ y, Tight y ∧ len (x-y) ≤ 12 * (3-L x) :=
  stability support ((bounded_iff x).mp h)

theorem score_stable {x} (h : Bounded x) (hv : 0 < variance (value x))
    {ε : ℝ} (he : 0 ≤ ε) (hs : score x ≤ 16/9 * (1+ε)) :
    ∃ y, Tight y ∧ len (x-y) ≤ 36 * (1 - 1/√(1+ε)) :=
  near support h hv he hs

theorem exactly_960 : ∃ f : Fin 960 → X, Function.Injective f ∧
    ∀ x, (Bounded x ∧ 0 < variance (value x) ∧ score x = 16/9) ↔ ∃ i, f i = x := by
  obtain ⟨f,inj,r⟩ := count
  refine ⟨f,inj,fun x => ?_⟩
  rw [← r]
  constructor
  · rintro ⟨h,hv,e⟩
    exact (equality h hv).mp e
  · intro t
    obtain ⟨h,v,_,e⟩ := attain t
    exact ⟨h,by rw [v]; norm_num,e⟩

namespace PaperOneChecks
-- A missing endpoint, a false endpoint, a different center, and a broken basis.
private def sample := include_str "SixData/cone01.txt"
example : trial 1 sample = true := by native_decide
example : trial 1 (sample.trim.dropRight 2) = false := by native_decide
example : trial 1 (sample.replace "\n3 133 " "\n1 133 ") = false := by native_decide
example : trial 0 sample = false := by native_decide
example : trial 1 ("0 " ++ sample) = false := by native_decide
example : supports [1] [2] [3] = true := by native_decide
example : supports [1] [2] [4] = false := by native_decide
example : supports [1] [2^31] [1+2^31] = true := by native_decide
example : supports [1] [2^31] [2^30] = false := by native_decide

end PaperOneChecks

#print axioms bound
#print axioms equality
#print axioms exactly_960
#print axioms stable
#print axioms score_stable

end OpenRecursion.Math.Six
