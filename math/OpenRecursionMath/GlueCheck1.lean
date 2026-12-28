import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch1 := ((include_str "GlueData/batch1.txt").splitOn "|").toArray
theorem upgrade1 (s : Seed) (lo : 6 ≤ s.val) (hi : s.val < 7)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 6 ≤ s.val → s.val < 7 →
      trial s (batch1[s.val-6]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
