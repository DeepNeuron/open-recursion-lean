import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch6 := ((include_str "GlueData/batch6.txt").splitOn "|").toArray
theorem upgrade6 (s : Seed) (lo : 74 ≤ s.val) (hi : s.val < 128)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 74 ≤ s.val → s.val < 128 →
      trial s (batch6[s.val-74]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
