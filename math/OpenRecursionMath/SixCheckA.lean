import OpenRecursionMath.SixModel
namespace OpenRecursion.Math.Six
set_option maxHeartbeats 0

theorem upgrade5 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 5)) < ip b x) :
    ∃ k, ip b (point (seed 5)) < ip b (point (dest k)) := by
  have certificate : trial 5 (include_str "SixData/cone05.txt") = true := by native_decide
  exact solve_spec certificate hx imp

end OpenRecursion.Math.Six
