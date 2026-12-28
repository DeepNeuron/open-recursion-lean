import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch3 := ((include_str "MoveData/batch3.txt").splitOn "|").toArray
theorem upgrade3 (s : Seed) (lo : 56 ≤ s.val) (hi : s.val < 64)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 56 ≤ s.val → s.val < 64 →
      trial s (batch3[s.val-56]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
