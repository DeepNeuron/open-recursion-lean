import OpenRecursionMath.Interference

/-! Rational spectra, convex extension, and score implications.
Enumeration, symmetry reduction, and coverage of the contact cones are external. -/
namespace OpenRecursion.Math.Collective
open Finset
noncomputable section

def seven : List (ℕ × ℕ) :=
  [(0,1), (7,48), (7,20), (91,242), (7,18), (49,108)]

def eight : List (ℕ × ℕ) :=
  [(0,1), (7,64), (5,32), (3,16), (7,32), (15,64), (1,4), (13,49), (17,64), (5,18), (29,98), (39,128), (5,16), (517,1568), (11,32), (3,8), (7,18), (25,64), (2,5), (27,64), (7,16), (4,9), (12,25), (1,2)]

def evenPart : List (ℕ × ℕ) :=
  [(45,16), (72,25), (3,1), (207,64), (13,4), (162,49), (27,8), (18,5), (180,49), (4,1), (17,4), (9,2), (6,1), (27,4)]

def oddPart : List (ℕ × ℕ) :=
  [(36,25), (72,49), (180,121), (432,289), (3,2), (14,9), (80,49), (27,16), (288,169), (16,9), (216,121), (2,1), (9,4)]

def valid (u v : ℕ) (p : ℕ × ℕ) : Prop := 0 < p.2 ∧ p.1*v ≤ p.2*u
instance (u v : ℕ) (p : ℕ × ℕ) : Decidable (valid u v p) := by unfold valid; infer_instance

theorem checked :
    (∀ r ∈ seven, valid 49 108 r) ∧ (∀ r ∈ eight, valid 1 2 r) ∧
    (∀ r ∈ evenPart, valid 27 4 r) ∧ (∀ r ∈ oddPart, valid 9 4 r) := by decide

theorem rational_bound {u v : ℕ} {p : ℕ × ℕ} (h : valid u v p) (hv : 0 < v) :
    (p.1 : ℝ)/p.2 ≤ (u : ℝ)/v := by
  apply (div_le_div_iff₀ (by exact_mod_cast h.1) (by exact_mod_cast hv)).mpr
  rw [mul_comm (u : ℝ)]
  exact_mod_cast h.2

/-- A bound on squared norm at every vertex extends to its convex hull.
For a pointed cone first slice at unit positive cost. -/
theorem convex_energy {J E : Type} [Fintype J] [Fintype E]
    (w : E → ℝ) (r : J → E → ℝ) (c : J → ℝ) (K : ℝ)
    (nn : ∀ j, 0 ≤ c j) (one : ∑ j, c j = 1)
    (cover : ∀ e, ∑ j, c j * r j e = w e)
    (cap : ∀ j, ∑ e, r j e ^ 2 ≤ K) :
    ∑ e, w e ^ 2 ≤ K := by
  have single (e : E) : w e ^ 2 ≤ ∑ j, c j * r j e ^ 2 := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left
        (show 2*w e*r j e - w e^2 ≤ r j e^2 by nlinarith [sq_nonneg (r j e-w e)]) (nn j)
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul,
      show ∀ j, c j * (2*w e*r j e) = 2*w e * (c j * r j e) from fun j => by ring,
      ← mul_sum, cover, one] at h
    linarith only [h]
  have h := sum_le_sum (s := univ) fun e _ => single e
  rw [sum_comm] at h
  simp_rw [← mul_sum] at h
  have h' := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (cap j) (nn j)
  rw [← sum_mul, one, one_mul] at h'
  exact h.trans h'

/-- Scores use the normalized output. Twice the energy is the sum of loads. -/
theorem seven_bound (S D : ℝ) (pos : 0 < S) (load : 2*S ≤ 7*D)
    (cap : S ≤ 49/108) : 864/343 ≤ 4*D/S^2 := by
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  linarith [mul_le_mul_of_nonneg_right cap pos.le]

theorem eight_bound (S D : ℝ) (pos : 0 < S) (load : 2*S ≤ 8*D)
    (cap : S ≤ 1/2) : 2 ≤ 4*D/S^2 := by
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  linarith [mul_le_mul_of_nonneg_right cap pos.le]

theorem separation (n S D projected cap : ℝ) (hn : 0 < n) (pos : 0 < S)
    (load : 2*S ≤ n*D) (h : projected ≤ cap)
    (win : 4*D/S^2 < 16/9) :
    9/(2*n) - cap < S - projected := by
  have t := (div_lt_iff₀ (pow_pos pos 2)).mp win
  have step : 9 < 2*n*S := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith [mul_lt_mul_of_pos_left t hn]
  have lt := (div_lt_iff₀ (show 0 < 2*n by linarith)).mpr
    (show 9 < S*(2*n) by linarith)
  linarith

/-- C is core energy, B crossing energy, L exterior energy and d the
deficit in projection onto the unit-box triangle. -/
theorem near_triangle (C B L S D d : ℝ)
    (total : S = C+B+L) (pos : 0 < S) (cross : 0 < B)
    (peak : 2*C+B ≤ 6*D) (small : d ≤ 2/15) (nonneg : 0 ≤ d)
    (proj : 3/4*(1-d)^2 ≤ S)
    (even : C+L ≤ 3/4 - 3/2*d + 27/4*d^2)
    (odd : B ≤ 9/4*d^2) (outside : L ≤ d^2) :
    16/9 < 4*D/S^2 := by
  have pd : 0 < d := lt_of_le_of_ne nonneg (by intro h; rw [← h] at odd; linarith)
  have ds := mul_le_mul_of_nonneg_right small nonneg
  have top : S ≤ 3/4 - 3/10*d := by linarith
  have bot : 3/8 ≤ S := by linarith [sq_nonneg d]
  have hs : B/2 + L < (3/4-3/10*d)*(1-4/3*(3/4-3/10*d)) := by linarith
  have prod := mul_nonneg (sub_nonneg.mpr top)
    (show 0 ≤ 4/3*((3/4-3/10*d)+S)-1 by linarith)
  apply (lt_div_iff₀ (pow_pos pos 2)).mpr
  linarith only [total, peak, hs, prod]


/-- Strictness survives a sum of blocks when half-ranges add and at
least one local inequality is strict at the global peak norm. -/
theorem join {I : Type} [Fintype I] (s r : I → ℝ) (t : ℝ)
    (pos : 0 < ∑ i, s i) (bounds : ∀ i, 2*s i ≤ 3*r i*t)
    (strict : ∃ i, 2*s i < 3*r i*t) :
    16/9 < 4*t^2*(∑ i, r i)^2/(∑ i, s i)^2 := by
  obtain ⟨j,hj⟩ := strict
  have h := sum_lt_sum (s := univ) (fun i _ => bounds i) ⟨j,mem_univ _,hj⟩
  rw [← mul_sum, ← sum_mul, ← mul_sum] at h
  have hh := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) pos.le) (by decide : 2 ≠ 0)
  apply (lt_div_iff₀ (pow_pos pos 2)).mpr
  linarith only [hh]

/-- k new leaves of unit weight, attached to a triangle of edge magnitude m. -/
theorem bridge (m k : ℝ) (hm : 1 ≤ m) (hk : 0 < k) :
    16/9 < 4*(4*m^2+k)*(4*m+k)^2/(12*m^2+k)^2 := by
  have hp : 0 < 12*m^2+k := by linarith [sq_nonneg m]
  have h : 4/3*(12*m^2+k) < 4*m*(4*m+k) := by
    linarith [mul_le_mul_of_nonneg_right hm hk.le]
  have hh := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) hp.le) (by decide : 2 ≠ 0)
  apply (lt_div_iff₀ (pow_pos hp 2)).mpr
  linarith only [hh, mul_nonneg hk.le (sq_nonneg (4*m+k))]

section Coverage

variable {J E : Type} [Fintype J] [Fintype E]
variable (w : E → ℝ) (v : J → E → ℝ) (c : J → ℝ)
    (nn : ∀ j, 0 ≤ c j) (one : ∑ j, c j = 1)
    (cover : ∀ e, ∑ j, c j * v j e = w e)
    (pos : 0 < ∑ e, w e ^ 2) (D : ℝ)

include nn one cover pos in
theorem seven_certificate
    (load : 2 * (∑ e, w e ^ 2) ≤ 7*D)
    (table : ∀ j, ∃ p ∈ seven, ∑ e, v j e ^ 2 = (p.1 : ℝ)/p.2) :
    864/343 ≤ 4*D/(∑ e, w e ^ 2)^2 := by
  apply seven_bound _ _ pos load
  apply convex_energy w v c _ nn one cover
  intro j
  obtain ⟨p,hp,h⟩ := table j
  rw [h]
  simpa using rational_bound (checked.1 p hp) (by decide)

include nn one cover pos in
theorem eight_certificate
    (load : 2 * (∑ e, w e ^ 2) ≤ 8*D)
    (table : ∀ j, ∃ p ∈ eight, ∑ e, v j e ^ 2 = (p.1 : ℝ)/p.2) :
    2 ≤ 4*D/(∑ e, w e ^ 2)^2 := by
  apply eight_bound _ _ pos load
  apply convex_energy w v c _ nn one cover
  intro j
  obtain ⟨p,hp,h⟩ := table j
  rw [h]
  simpa using rational_bound (checked.2.1 p hp) (by decide)

end Coverage
end
end OpenRecursion.Math.Collective
