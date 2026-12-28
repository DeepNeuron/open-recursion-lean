import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch6 := ((include_str "MoveData/batch6.txt").splitOn "|").toArray
theorem upgrade6 (s : Seed) (lo : 66 ≤ s.val) (hi : s.val < 67)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 66 ≤ s.val → s.val < 67 →
      trial s (batch6[s.val-66]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
