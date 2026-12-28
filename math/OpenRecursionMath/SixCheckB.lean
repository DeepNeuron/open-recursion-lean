import OpenRecursionMath.SixModel
namespace OpenRecursion.Math.Six
set_option maxHeartbeats 0

theorem upgrade2 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 2)) < ip b x) :
    ∃ k, ip b (point (seed 2)) < ip b (point (dest k)) := by
  have certificate : trial 2 (include_str "SixData/cone02.txt") = true := by native_decide
  exact solve_spec certificate hx imp

end OpenRecursion.Math.Six
