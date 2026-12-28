import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch5 := ((include_str "GlueData/batch5.txt").splitOn "|").toArray
theorem upgrade5 (s : Seed) (lo : 21 ≤ s.val) (hi : s.val < 74)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 21 ≤ s.val → s.val < 74 →
      trial s (batch5[s.val-21]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
