import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch7 := ((include_str "MoveData/batch7.txt").splitOn "|").toArray
theorem upgrade7 (s : Seed) (lo : 67 ≤ s.val) (hi : s.val < 98)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 67 ≤ s.val → s.val < 98 →
      trial s (batch7[s.val-67]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
