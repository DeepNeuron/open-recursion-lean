import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch9 := ((include_str "MoveData/batch9.txt").splitOn "|").toArray
theorem upgrade9 (s : Seed) (lo : 150 ≤ s.val) (hi : s.val < 276)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 150 ≤ s.val → s.val < 276 →
      trial s (batch9[s.val-150]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
