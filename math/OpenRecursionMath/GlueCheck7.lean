import OpenRecursionMath.GlueModel
namespace OpenRecursion.Math.Glue
set_option maxHeartbeats 0
def batch7 := ((include_str "GlueData/batch7.txt").splitOn "|").toArray
theorem upgrade7 (s : Seed) (lo : 128 ≤ s.val) (hi : s.val < 182)
    {x b : X} (hx : Box rows x) (imp : ip b (point (seed s)) < ip b x) :
    ∃ k, ip b (point (seed s)) < ip b (point (dest k)) := by
  have cert : ∀ s : Seed, 128 ≤ s.val → s.val < 182 →
      trial s (batch7[s.val-128]?.getD "") = true := by native_decide
  exact solve_spec (cert s lo hi) hx imp
end OpenRecursion.Math.Glue
