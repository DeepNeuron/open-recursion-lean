import OpenRecursionMath.GlueOrbit
namespace OpenRecursion.Math.Glue
open Finset
abbrev S : ℤ := 232792560

def wire (j : Col) : Bool := 0 < j.val && j.val ≤ 8
def squareZ (v : Z) (f : Col → Bool) : ℤ := ∑ j, if f j then v j ^ 2 else 0
def wireZ (v : Z) := squareZ v wire
def fee (v : Z) (i : Leaf) : ℤ :=
  (Nat.sqrt (squareZ v (inc (site i))).toNat : ℤ) + 1
def costZ (v : Z) : ℤ := ∑ i, fee v i

-- Rounded bounds are used only off the exceptional pair. Precomputation
-- keeps the 234 x 234 check independent of repeated root evaluations.
def costs := Array.ofFn (fun i => costZ (seed i))
def ports := Array.ofFn (fun i => wireZ (seed i))
def bill (s : Seed) := costs[s.val]?.getD 0
def loadZ (s : Seed) := ports[s.val]?.getD 0
def tilt (s : Seed) := |seed s 16|
def direct (s : Seed) := |seed s 0|
def margin (s t : Seed) : ℤ :=
  11 * (tilt t + tilt s) * S - 4 * (tilt t * bill s + tilt s * bill t)
def penalty (s t : Seed) : ℤ :=
  2 * (tilt t ^ 2 * loadZ s + tilt s ^ 2 * loadZ t) +
    4 * (tilt t * direct s + tilt s * direct t)^2

set_option maxHeartbeats 0 in
theorem data : ∀ s, bill s = costZ (seed s) ∧ loadZ s = wireZ (seed s) ∧
    (∀ i, 0 ≤ fee (seed s) i ∧ squareZ (seed s) (inc (site i)) ≤ fee (seed s) i ^ 2) ∧
    tilt s ≤ S := by native_decide

set_option maxHeartbeats 0 in
theorem pairs : ∀ s t, 0 < tilt s → 0 < tilt t → ¬ (s = 0 ∧ t = 0) →
    0 ≤ margin s t ∧ 16 * penalty s t ≤ margin s t ^ 2 := by native_decide

noncomputable section
def square (x : X) (f : Col → Bool) : ℝ := ∑ j, if f j then x j ^ 2 else 0
def P (x : X) := ∑ i : Leaf, √(square x (inc (site i)))
def U (x : X) := square x wire
def A (x : X) := |x 16|
def D (x : X) := |x 0|
def mix (x y : X) (q p : ℝ) :=
  2 * (q^2 * U x + p^2 * U y) + 4 * (q * D x + p * D y)^2

theorem square_cast (v f) : square (liftZ v) f = (squareZ v f : ℝ) := by
  simp only [square,liftZ,squareZ,Int.cast_sum]
  apply sum_congr rfl; intro i _
  split <;> simp

theorem root_cost (s) : P (liftZ (seed s)) ≤ (bill s : ℝ) := by
  rw [(data s).1,costZ,Int.cast_sum]
  apply sum_le_sum
  intro i _
  rw [square_cast,Real.sqrt_le_iff]
  obtain ⟨a,b⟩ := (data s).2.2.1 i
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem invariant {s v} (h : Orbit s v) :
    P (liftZ v) = P (liftZ (seed s)) ∧ U (liftZ v) = (loadZ s : ℝ) ∧
    A (liftZ v) = (tilt s : ℝ) ∧ D (liftZ v) = (direct s : ℝ) := by
  induction h with
  | root =>
    rw [U,square_cast,(data s).2.1]
    simp [wireZ,A,D,liftZ,tilt,direct]
  | @act v h g ih =>
    have sq (f f' : Col → Bool) (e : ∀ j, f' (src g j) = f j) :
        square (liftZ (step g v)) f' = square (liftZ v) f := by
      symm
      apply Fintype.sum_equiv (perm g)
      intro j
      simp only [perm,Equiv.coe_fn_mk,e,liftZ,step,(basic g j).1]
      split_ifs <;> simp
    have wires : ∀ g j, wire (src g j) = wire j := by native_decide
    have fix : ∀ g, src g 0 = 0 ∧ src g 16 = 16 := by native_decide
    have pr : P (liftZ v) = P (liftZ (step g v)) := by
      apply Fintype.sum_equiv (leafPerm g)
      intro i
      exact congrArg Real.sqrt (sq _ _ (sites g i).2).symm
    rw [← pr,U,sq wire wire (wires g)]
    refine ⟨ih.1,ih.2.1,?_,?_⟩
    · rw [← ih.2.2.1]; simp only [A,liftZ,step,(fix g).2]; split <;> simp
    · rw [← ih.2.2.2]; simp only [D,liftZ,step,(fix g).1]; split <;> simp

end
end OpenRecursion.Math.Glue
