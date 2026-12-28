import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch8 := ((include_str "GlueData/batch8.txt").splitOn "|").toArray
theorem upgrade8 (s : Seed) (lo : 182 ≤ s.val) (hi : s.val < 234)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 182 ≤ s.val → s.val < 234 →
      trial s (batch8[s.val-182]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
