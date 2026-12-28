import OpenRecursionMath.SixPhysical
namespace OpenRecursion.Math.Six
open Walsh

def changeInput (g : Move) (t : Cube Site) : Cube Site :=
  fun i => if g.val = i.val+5 then !(t i) else t (siteMap g i)

theorem action (g : Move) (x : X) (t : Cube Site) :
    value (turn g x) t = sign (g == 11) * value x (changeInput g t) := by
  have h : ∀ g t, step g (row t false) = row (changeInput g t) (g == 11) := by native_decide
  have e := eval_row (turn g x) t false
  rw [← exchange,← lift_step,h,eval_row] at e
  simpa [sign] using e.symm

def cyclic (t : Cube Site) : ℤ :=
  let a := fun i => if t i then (-1 : ℤ) else 1
  (a 0 + a 1) * (a 2 - a 3) + (a 2 + a 3) * (a 4 - a 5) + (a 4 + a 5) * (a 0 - a 1)

theorem triangle_formula (t : Cube Site) : value (point (seed 11)) t = (cyclic t : ℝ) / 4 := by
  have m : ∀ t, dot (row t false) (seed 11) = 210 * cyclic t := by native_decide
  have e := eval_row (point (seed 11)) t false
  rw [show sign false = 1 by rfl,one_mul,point,ip_mul,← dot_cast,m] at e
  rw [point,← e]; push_cast; ring

/-- All 64 values are checked, including the antipodal duplicates. -/
theorem sharp_example : Bounded (point (seed 11)) ∧
    variance (value (point (seed 11))) = 3/4 ∧ peak (point (seed 11)) = 1/4 ∧
    score (point (seed 11)) = 16/9 := attain ⟨_,.root,rfl⟩

end OpenRecursion.Math.Six
