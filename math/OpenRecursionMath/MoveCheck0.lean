import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch0 := ((include_str "MoveData/batch0.txt").splitOn "|").toArray
theorem upgrade0 (s : Seed) (lo : 53 ≤ s.val) (hi : s.val < 54)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 53 ≤ s.val → s.val < 54 →
      trial s (batch0[s.val-53]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
