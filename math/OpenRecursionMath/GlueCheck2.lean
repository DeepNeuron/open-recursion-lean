import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch2 := ((include_str "GlueData/batch2.txt").splitOn "|").toArray
theorem upgrade2 (s : Seed) (lo : 7 ≤ s.val) (hi : s.val < 12)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 7 ≤ s.val → s.val < 12 →
      trial s (batch2[s.val-7]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
