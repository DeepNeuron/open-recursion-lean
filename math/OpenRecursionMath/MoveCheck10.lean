import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch10 := ((include_str "MoveData/batch10.txt").splitOn "|").toArray
theorem upgrade10 (s : Seed) (lo : 276 ≤ s.val) (hi : s.val < 459)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 276 ≤ s.val → s.val < 459 →
      trial s (batch10[s.val-276]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
