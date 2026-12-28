import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch4 := ((include_str "GlueData/batch4.txt").splitOn "|").toArray
theorem upgrade4 (s : Seed) (lo : 13 ≤ s.val) (hi : s.val < 21)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 13 ≤ s.val → s.val < 21 →
      trial s (batch4[s.val-13]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
