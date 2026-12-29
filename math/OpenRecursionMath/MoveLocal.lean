import OpenRecursionMath.MoveQuadrant
namespace OpenRecursion.Math.Move
open Finset
noncomputable section

theorem fan_minor (x : X) (i : Site) : ∃ b, ip b x = √(fan x i) ∧ ∀ y, ip b y ≤ √(fan y i) := by
  let p (y : X) (j : Col) := if filterRow i j then y j else 0
  have u (y) : ∑ j, p y j ^ 2 = fan y i := by simp [p,fan,ite_pow]
  let a := √(fan x i)
  refine ⟨a⁻¹ • p x,?_⟩
  have e (y) : ip (a⁻¹ • p x) y = (∑ j, p x j * p y j)/a := by
    rw [ip_symm,ip_mul,ip_symm,← div_eq_inv_mul]
    congr 1
    apply sum_congr rfl;intro j _
    cases e : filterRow i j <;> simp [p,e]
  have s : a^2 = fan x i := Real.sq_sqrt (fan_nn x i)
  constructor
  · rw [e];simp_rw [← sq];rw [u,← s]
    rw [Real.sqrt_sq (show 0 ≤ a from Real.sqrt_nonneg _)]
    by_cases z : a = 0
    · simp [z]
    field_simp; ring
  intro y;rw [e]
  rcases (Real.sqrt_nonneg (fan x i)).eq_or_lt with z|z
  · change 0 = a at z
    rw [← z,div_zero];exact Real.sqrt_nonneg _
  rw [div_le_iff₀ z]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (fan_nn y i),s,mul_comm,← u,← u]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem direction (x : X) (j : Col) :
    ∃ g, onAxis g j ∧ side g x ∧ ∀ y, side g y → ip g y = |y j| := by
  by_cases e : 0 ≤ x j
  · refine ⟨unit j,fun y => by rw [ip_unit],by rwa [side,ip_unit],?_⟩
    intro y h; rw [side,ip_unit] at h;rw [ip_unit,abs_of_nonneg h]
  have m (y : X) : ip (-unit j) y = -y j := by
    rw [← ip_unit j y];simp [ip,neg_mul,sum_neg_distrib]
  refine ⟨-unit j,fun y => by rw [m,neg_eq_zero],by rw [side,m];linarith,?_⟩
  intro y h;rw [side,m] at h;rw [m,abs_of_nonpos (by linarith)]

theorem local_price (w : Site → Weight) {x r} (hr : 0 ≤ r) (hx : Budget r x) :
    bill w x ≤ 3*r := by
  obtain ⟨g,ag,gx,eg⟩ := direction x 16
  obtain ⟨k,ak,kx,ek⟩ := direction x 17
  choose a ae au using fan_minor x
  choose d da de dd using direction x
  let p (i : Site) : X := if i.val < 2 then g else if i.val < 4 then k else 0
  let b (i : Site) := (w i).a • a i + (w i).c • d (joint i) + price (w i) • p i
  let c : X := fun j => ∑ i, b i j
  have eq (y) (l : side g y) (m : side k y) :
      ip c y = ∑ i, ((w i).a * ip (a i) y + (w i).c * ip (d (joint i)) y + price (w i)*tilt y i) := by
    have u : ip c y = ∑ i, ip (b i) y := by
      simp only [ip,c,sum_mul];rw [sum_comm]
    rw [u]
    apply sum_congr rfl;intro i _
    have pe : ip (p i) y = tilt y i := by
      unfold p tilt;split
      · exact eg _ l
      split
      · exact ek _ m
      simp [ip]
    unfold b
    rw [ip_aff,ip_aff,pe,ip_symm,ip_mul,ip_symm]
  have sub (y) (l : side g y) (m : side k y) : ip c y ≤ bill w y := by
    rw [eq _ l m]
    apply sum_le_sum;intro i _
    apply add_le_add _ le_rfl
    apply add_le_add (mul_le_mul_of_nonneg_left (au _ _) (w i).ha)
    apply mul_le_mul_of_nonneg_left _ (w i).hc
    have u : ip (d (joint i)) y ≤ |y (joint i)| := by
      by_cases z : side (d (joint i)) y
      · exact (dd _ _ z).le
      exact le_trans (le_of_not_ge z) (abs_nonneg _)
    exact u
  have exactness : ip c x = bill w x := by
    rw [eq _ gx kx]
    apply sum_congr rfl;intro i _
    rw [ae,term,dd _ _ (de _)]
  rw [← exactness]
  have l := quadrant c g k w ag ak sub
  by_contra! bad
  let s := (ip c x + 3*r)/6
  have h : Budget s x := fun a ha => (hx a ha).trans (by unfold s;linarith)
  have e := l x s (by unfold s;linarith) h ⟨gx,kx⟩
  unfold s at e;linarith
end
end OpenRecursion.Math.Move
