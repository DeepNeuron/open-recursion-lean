import OpenRecursionMath.LoopBound

/-! The reduced problem for weighted directed gates. Each nonzero transition
uses two consecutive pair states. Pack xs a bounds every sum obtained by
skipping an entry or taking it and skipping its successor. -/
namespace OpenRecursion.Math.Loop.Gates
noncomputable section

def Pack : List ℝ → ℝ → Prop
  | [], a => 0 ≤ a
  | x::xs, a => Pack xs a ∧ Pack xs.tail (a-x)
termination_by l _ => l.length
decreasing_by all_goals simp <;> omega

def Caps : List ℝ → ℝ → Prop
  | [], _ => True
  | x::xs, p => 0 ≤ x ∧ x ≤ p ∧ (∀ y ∈ xs.head?, x + y ≤ p) ∧ Caps xs p

def squares (l : List ℝ) := (l.map (fun x => x^2)).sum

theorem pack_path (x xs) {a b p} (f : Pack (x::xs) a) (g : Pack xs b)
    (c : Caps (x::xs) p) (ab : b ≤ a) :
    squares (x::xs) ≤ p*b + x*(a-b) := by
  induction xs generalizing x a b with
  | nil =>
    simp only [Pack,List.tail_nil] at f g
    rw [Caps] at c
    simp [squares]
    nlinarith [mul_nonneg c.1 f.2,mul_le_mul_of_nonneg_right c.2.1 g]
  | cons y ys ih =>
    rw [Pack,List.tail_cons] at f
    rw [Caps] at c
    have e : x+y ≤ p := c.2.2.1 y (by simp)
    have d : Pack ys b := by rw [Pack] at g; exact g.1
    rw [show squares (x::y::ys) = x^2+squares (y::ys) by simp [squares]]
    rcases le_total b (a-x) with h|h
    · have k := ih y g d c.2.2.2 le_rfl
      nlinarith [mul_le_mul_of_nonneg_left h c.1]
    have k := ih y g f.2 c.2.2.2 h
    nlinarith [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h)]

def DeletedPaths (l : List ℝ) (p : ℝ) :=
  ∀ u x v, l = u ++ x::v → Pack (v++u) 1 ∧ Caps (v++u) p

theorem delete_bound {l p} (f : DeletedPaths l p) (hp : 0 ≤ p) (x) (m : x ∈ l) :
    squares l - p ≤ x^2 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  obtain ⟨g,c⟩ := f u x v rfl
  have e : squares (v++u) ≤ p := by
    generalize v++u = r at g c ⊢
    cases r with
    | nil => simpa [squares] using hp
    | cons y ys =>
      have d : Pack ys 1 := by rw [Pack] at g; exact g.1
      simpa using pack_path y ys g d c le_rfl
  simp only [squares,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at e ⊢
  linarith

theorem lower_sum (l : List ℝ) (d : ℝ) (h : ∀ x ∈ l, d ≤ x^2) :
    l.length*d ≤ squares l := by
  induction l with
  | nil => simp [squares]
  | cons x xs ih =>
    have k := ih (fun y m => h y (by simp [m]))
    have j := h x (by simp)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,squares,List.map_cons,List.sum_cons] at k ⊢
    linarith

theorem directed {l p} (f : DeletedPaths l p) (hp : 0 ≤ p)
    (n : 3 ≤ l.length) (v : 0 < squares l) :
    16/9 ≤ 4*((l.length:ℝ)-1)^2/(l.length:ℝ)^2 ∧
      4*((l.length:ℝ)-1)^2/(l.length:ℝ)^2 ≤ 4*p^2/(squares l)^2 := by
  have a : (3:ℝ) ≤ l.length := by exact_mod_cast n
  have b : 0 < (l.length:ℝ) := by linarith
  have m : ((l.length:ℝ)-1)*squares l ≤ (l.length:ℝ)*p := by
    linarith [lower_sum l _ (delete_bound f hp)]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show (0:ℝ) ≤ 5*l.length-3 by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (mul_nonneg (by linarith) v.le) m 2
  rw [mul_pow,mul_pow] at h
  linarith
#print axioms directed
end
end OpenRecursion.Math.Loop.Gates
