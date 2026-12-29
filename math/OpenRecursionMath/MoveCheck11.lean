import OpenRecursionMath.MoveModel
namespace OpenRecursion.Math.Move
set_option maxHeartbeats 0
def batch11 := ((include_str "MoveData/batch11.txt").splitOn "|").toArray
theorem upgrade11 (s : Seed) (lo : 459 ≤ s.val) (hi : s.val < 638)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 459 ≤ s.val → s.val < 638 →
      trial s (batch11[s.val-459]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Move
