import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch1 := ((include_str "MoveData/batch1.txt").splitOn "|").toArray
theorem upgrade1 (s : Seed) (lo : 54 ≤ s.val) (hi : s.val < 55)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 54 ≤ s.val → s.val < 55 →
      trial s (batch1[s.val-54]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
