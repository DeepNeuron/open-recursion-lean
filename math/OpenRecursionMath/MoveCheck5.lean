import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch5 := ((include_str "MoveData/batch5.txt").splitOn "|").toArray
theorem upgrade5 (s : Seed) (lo : 65 ≤ s.val) (hi : s.val < 66)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 65 ≤ s.val → s.val < 66 →
      trial s (batch5[s.val-65]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
