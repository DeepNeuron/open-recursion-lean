import OpenRecursionMath.SixBounds
namespace OpenRecursion.Math.Six
open Finset
noncomputable section

def len (x : X) := √(ip x x)
theorem nn (x : X) : 0 ≤ ip x x := sum_nonneg fun _ _ => mul_self_nonneg _
theorem len_nn (x : X) : 0 ≤ len x := Real.sqrt_nonneg _
theorem len_sq (x : X) : len x ^ 2 = ip x x := Real.sq_sqrt (nn x)

theorem same {x y : X} (h : len (x-y) ≤ 0) : x = y := by
  have hz := le_antisymm h (len_nn _)
  have e := (len_sq (x-y)).symm
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at e
  funext j
  have t := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun k => (x-y) k * (x-y) k)
    (fun _ _ => mul_self_nonneg _)).mp e j (mem_univ j)
  simpa [sub_eq_zero] using t

theorem ip_add (a x y : X) : ip a (x+y) = ip a x + ip a y := by
  simp [ip,mul_add,sum_add_distrib]

theorem plus (x y : X) : ip (x+y) (x+y) = ip x x + ip y y + 2 * ip x y := by
  rw [ip_add,ip_symm _ x,ip_symm _ y,ip_add,ip_add,ip_symm y x]; ring

theorem sub (x y : X) : ip (x-y) (x-y) = ip x x + ip y y - 2 * ip x y := by
  rw [ip_sub,ip_symm _ x,ip_symm _ y,ip_sub,ip_sub,ip_symm y x]; ring

theorem cs (x y : X) : ip x y ^ 2 ≤ ip x x * ip y y := by
  simpa only [ip,sq] using sum_mul_sq_le_sq_mul_sq univ x y

theorem ip_le (x y : X) : ip x y ≤ len x * len y := by
  have h := cs x y
  rw [← len_sq,← len_sq y,← mul_pow] at h
  nlinarith [mul_nonneg (len_nn x) (len_nn y)]

def part (x : X) (i : Site) : X := fun j => if inc i j then x j else 0

theorem part_eq (x : X) (i : Site) : ip (part x i) (part x i) = mass x i := by
  apply sum_congr rfl
  intro j _
  unfold part
  split <;> simp [sq]

def dual (x : X) : X := fun j => ∑ i, part x i j / len (part x i)

theorem dual_sum (x y : X) :
    ip (dual x) y = ∑ i, ip (part x i) (part y i) / len (part x i) := by
  unfold ip dual
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [div_mul_eq_mul_div]
  simp only [part]
  split <;> simp

theorem dual_eq (x : X) : ip (dual x) x = L x := by
  rw [dual_sum]
  apply sum_congr rfl
  intro i _
  rw [← len_sq,show √(mass x i) = len (part x i) by rw [← part_eq]; rfl]
  by_cases e : len (part x i) = 0
  · simp [e]
  field_simp; ring

theorem dual_le (x y : X) : ip (dual x) y ≤ L y := by
  rw [dual_sum]
  apply sum_le_sum
  intro i _
  rw [show √(mass y i) = len (part y i) by rw [← part_eq]; rfl]
  rcases (len_nn (part x i)).eq_or_lt with h|h
  · rw [← h,div_zero]; exact len_nn _
  rw [div_le_iff₀ h,mul_comm]; exact ip_le _ _

theorem dual_norm (x : X) : ip (dual x) (dual x) ≤ 12 := by
  have aux (y : X) : L y ^ 2 ≤ 12 * ip y y := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Site => (1:ℝ)) (fun i => √(mass y i))
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Real.sq_sqrt (mass_nn y _),total,Site] at h
    unfold L
    norm_num at h
    unfold V at h
    nlinarith [sq_nonneg (y 15)]
  nlinarith [aux (dual x),dual_le x (dual x),nn (dual x)]

theorem root_bound (p : MaxPrinciple) {x} (hx : Box rows x) : L x ≤ 3 := by
  obtain ⟨v,hv,t⟩ := p x hx (dual x)
  rw [dual_eq] at t
  exact t.trans ((dual_le _ _).trans (limit_known hv))

end
end OpenRecursion.Math.Six
