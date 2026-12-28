import OpenRecursionMath

#check OpenRecursion.Math.Coherence.captured
#print axioms OpenRecursion.Math.Orbit.cover

open OpenRecursion.Math.QuarticEscape
open OpenRecursion.Math.Walsh

-- The original eight-bit endpoint and a larger instance use the same proof.
example : ratio (q := 1) (by decide) 1 = 32/9 := endpoint _
example : ratio (q := 1000) (by decide) 1 = 32/9 := endpoint _

-- A negative interior parameter and a coordinate outside the perturbed half.
example {q : ℕ} (hq : 0 < q) : ratio hq (-1/2) < ratio hq 0 :=
  (fourth_order_escape hq _ (by norm_num) (by norm_num) (by norm_num)).2.2.2.2

example {q : ℕ} (r : Fin q) (t : ℝ) :
    influence (value q t) (r, 7) = 1 / (4 * (q : ℝ))^2 := by
  rw [influence_formula, if_neg (by decide)]

#print axioms fourth_order_escape
#print axioms endpoint
#print axioms degree_two
