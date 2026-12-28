import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch8 := ((include_str "MoveData/batch8.txt").splitOn "|").toArray
theorem upgrade8 (s : Seed) (lo : 98 ≤ s.val) (hi : s.val < 150)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 98 ≤ s.val → s.val < 150 →
      trial s (batch8[s.val-98]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
