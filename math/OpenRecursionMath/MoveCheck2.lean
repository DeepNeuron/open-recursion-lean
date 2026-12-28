import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch2 := ((include_str "MoveData/batch2.txt").splitOn "|").toArray
theorem upgrade2 (s : Seed) (lo : 55 ≤ s.val) (hi : s.val < 56)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 55 ≤ s.val → s.val < 56 →
      trial s (batch2[s.val-55]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
