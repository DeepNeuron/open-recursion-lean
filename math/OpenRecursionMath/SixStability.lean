import OpenRecursionMath.SixCount
import OpenRecursionMath.SixDual

namespace OpenRecursion.Math.Six
noncomputable section

theorem diameter {x y : X} (a : ip x x ≤ 1) (b : ip y y ≤ 1) : len (x-y) ≤ 2 := by
  rw [len,Real.sqrt_le_iff,sub]
  have h := nn (x+y)
  rw [plus] at h
  exact ⟨by norm_num,by linarith⟩

theorem norm_box (p : MaxPrinciple) {x} (hx : Box rows x) : ip x x ≤ 1 := by
  obtain ⟨v,⟨s,hv⟩,e⟩ := p x hx x
  have t := nn (x-point v)
  rw [sub] at t
  linarith [norm_bound hv]

/-- At a maximizing triangle v, a different triangle u pays a linear penalty.
The quadratic penalty comes from Cauchy, then discreteness removes the square. -/
theorem loss {x : X} {v u : Z} (hv : Orbit 11 v) (hu : Known u)
    (hm : ip (dual x) (point u) ≤ ip (dual x) (point v)) :
    len (point u - point v) ≤ 12 * (3 - ip (dual x) (point u)) := by
  have low := (dual_le x (point u)).trans (limit_known hu)
  obtain ⟨s,h⟩ := hu
  by_cases a : s = 11
  · subst s
    by_cases e : u = v
    · subst u
      rw [sub_self,show len 0 = 0 by simp [len,ip]]
      linarith
    have d : 3/8 ≤ len (point u - point v)^2 := by
      rw [len_sq,sub,(tri h).1,(tri hv).1]
      linarith [overlap h hv e]
    have c := (cs (dual x) (point u + point v)).trans
      (mul_le_mul_of_nonneg_right (dual_norm x) (nn _))
    rw [ip_add,plus,(tri h).1,(tri hv).1] at c
    have penalty : len (point u - point v)^2 ≤ 2 * (3 - ip (dual x) (point u)) := by
      rw [len_sq,sub,(tri h).1,(tri hv).1]
      nlinarith [sq_nonneg (ip (dual x) (point u) + ip (dual x) (point v) - 6)]
    have aux : len (point u - point v) ≤ 2 * len (point u - point v)^2 := by
      nlinarith [sq_nonneg (len (point u - point v) - 1/2)]
    linarith
  have g := (dual_le x (point u)).trans (gap h a)
  linarith [diameter (norm_bound h) (norm_bound hv)]

theorem stability (p : MaxPrinciple) {x} (hx : Box rows x) :
    ∃ y, Tight y ∧ len (x-y) ≤ 12 * (3-L x) := by
  obtain ⟨v,hv,hm⟩ := maximal (dual x)
  obtain ⟨s,hv⟩ := hv
  by_cases a : s = 11
  · subst s
    refine ⟨point v,⟨v,hv,rfl⟩,?_⟩
    let q := x - point v
    let t := 12 * len q
    obtain ⟨u,hu,e⟩ := p x hx (q + t • dual x)
    have lin (z : X) : ip (q + t • dual x) z = ip q z + t * ip (dual x) z := by
      rw [ip_symm,ip_add,ip_mul,ip_symm z q,ip_symm z]
    rw [lin,lin,dual_eq] at e
    have d := (ip_le q (point u-point v)).trans
      (mul_le_mul_of_nonneg_left (loss hv hu (hm u hu)) (len_nn q))
    rw [ip_sub] at d
    have eq := len_sq q
    change len q ^ 2 = ip q (x-point v) at eq
    rw [ip_sub] at eq
    change len q ≤ _
    rcases (len_nn q).eq_or_lt with h|h
    · rw [← h]; linarith [root_bound p hx]
    apply le_of_mul_le_mul_left _ h
    unfold t at e
    linarith
  · obtain ⟨u,hu,e⟩ := p x hx (dual x)
    rw [dual_eq] at e
    have z := ((e.trans (hm u hu)).trans (dual_le _ _)).trans (gap hv a)
    refine ⟨point (seed 11),⟨_,.root,rfl⟩,?_⟩
    linarith [diameter (norm_box p hx) (norm_bound (Orbit.root (s := 11)))]

theorem root_eq (p : MaxPrinciple) {x} (hx : Box rows x) : L x = 3 ↔ Tight x := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := stability p hx
    rw [same (x := x) (y := y) (by linarith)]
    exact hy
  · rintro ⟨v,h,rfl⟩
    exact tri_L h
end
end OpenRecursion.Math.Six
