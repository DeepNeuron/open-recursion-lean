import OpenRecursionMath.Interference

/-! A local coefficient certificate and its transfer through an arbitrary
network of two-terminal cells. The finite cone computation supplying the
certificates is separate. No search result is imported as an axiom. -/
namespace OpenRecursion.Math.LatticeBound
open Finset Walsh
noncomputable section

variable {E B : Type} [Fintype E]

/-- A coefficient bound expressed in dual form. Each row of the
allocation uses only the edges incident to that physical bit. -/
def Certified (incident : B → E → Prop) (v : E → ℝ) (H : ℝ) : Prop :=
  ∀ (x : E → ℝ) (t : ℝ), 0 ≤ t →
    (∀ b, ∀ y : E → ℝ, (∀ e, ¬ incident b e → y e = 0) →
      (∀ e, incident b e → y e = x e) → ∑ e, y e ^ 2 ≤ t^2) →
    2 * ∑ e, v e * x e ≤ 3 * H * t

variable (incident : B → E → Prop)

theorem allocate [Fintype B] (v : E → ℝ) (H : ℝ) (a : B → E → ℝ) (q : B → ℝ)
    (split : ∀ e, ∑ b, a b e = 2*v e)
    (support : ∀ b e, ¬ incident b e → a b e = 0)
    (nn : ∀ b, 0 ≤ q b) (rows : ∀ b, ∑ e, a b e ^ 2 ≤ q b ^ 2)
    (budget : ∑ b, q b ≤ 3*H) : Certified incident v H := by
  classical
  intro x t ht loads
  have each (b : B) : ∑ e, a b e * x e ≤ q b * t := by
    let y := fun e => if incident b e then x e else 0
    have h := loads b y (fun e h => if_neg h) (fun e h => if_pos h)
    have p := sum_mul_sq_le_sq_mul_sq univ (a b) y
    have bound := p.trans (mul_le_mul (rows b) h
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [← mul_pow] at bound
    have eq (e : E) : a b e * y e = a b e * x e := by
      by_cases he : incident b e
      · simp [y,he]
      · simp [support b e he]
    simp_rw [eq] at bound
    by_contra! bad
    linarith only [bound, pow_lt_pow_left₀ bad (mul_nonneg (nn b) ht) (by decide : 2 ≠ 0)]
  have h := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_comm] at h
  simp_rw [← sum_mul,split,mul_assoc,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right budget ht)

/-- Nonnegative combinations of certified generators remain certified. -/
theorem combine {J : Type} [Fintype J] (r : J → E → ℝ) (h c : J → ℝ)
    (hn : ∀ j, 0 ≤ c j) (cert : ∀ j, Certified incident (r j) (h j)) :
    Certified incident (fun e => ∑ j, c j * r j e) (∑ j, c j * h j) := by
  intro x t ht loads
  have b := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (cert j x t ht loads) (hn j)
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_sum, sum_mul] at b ⊢
  apply le_trans _ (le_trans b _)
  · exact le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun e _ => by ring)
  · exact le_of_eq (sum_congr rfl fun j _ => by ring)

variable {U C : Type} [Fintype C]
variable (a b : C → U) (p : C → Bool → Bool → ℝ)

/-- Private witnesses for cells can be realized simultaneously. -/
theorem simultaneous {Y : Type} (f : C → Bool → Bool → Y → ℝ) (R : ℝ)
    (attain : ∀ i u v s, ∃ y, p i (xor u v) s = Walsh.sign s * f i u v y)
    (bound : ∀ (x : Cube U) (y : C → Y), |∑ i, f i (x (a i)) (x (b i)) (y i)| ≤ R)
    (x : Cube U) (s : Bool) :
    ∑ i, p i (xor (x (a i)) (x (b i))) s ≤ R := by
  let ex := fun i => attain i (x (a i)) (x (b i)) s
  let y := fun i => Classical.choose (ex i)
  have hy (i : C) : p i (xor (x (a i)) (x (b i))) s =
      Walsh.sign s * f i (x (a i)) (x (b i)) (y i) := Classical.choose_spec (ex i)
  simp_rw [hy, ← mul_sum]
  have h := abs_le.mp (bound x y)
  cases s
  · simpa [Walsh.sign] using h.2
  · simpa [Walsh.sign] using (neg_le_neg h.1)

variable [Fintype U] [DecidableEq U]

def cost (h : Bool → Bool → ℝ) : ℝ :=
  (h false false + h false true + (h true false + h true true))/4

/-- Each pair has unbiased parity. Different pairs can be arbitrarily
correlated, including repeated pairs and cycles of either holonomy. -/
theorem average (ab : ∀ i, a i ≠ b i) (R : ℝ)
    (box : ∀ (x : Cube U) (s : Bool), ∑ i, p i (xor (x (a i)) (x (b i))) s ≤ R) :
    ∑ i, cost (p i) ≤ R := by
  let g := fun i (x : Cube U) =>
    p i (xor (x (a i)) (x (b i))) false + p i (xor (x (a i)) (x (b i))) true
  have paired (i : C) (x : Cube U) :
      g i x + g i (flip (a i) x) = 4 * cost (p i) := by
    simp only [g, Walsh.flip, if_pos rfl, if_neg (ab i).symm, cost]
    cases x (a i) <;> cases x (b i) <;> simp <;> ring
  have total (i : C) : ∑ x, g i x = (Fintype.card (Cube U) : ℝ) * (2 * cost (p i)) := by
    have e : ∑ x, g i (flip (a i) x) = ∑ x, g i x :=
      Equiv.sum_comp (Function.Involutive.toPerm _ (flip_twice (a i))) (g i)
    have h : ∑ x, (g i x + g i (flip (a i) x)) = ∑ _x : Cube U, 4 * cost (p i) :=
      sum_congr rfl (fun x _ => paired i x)
    rw [sum_add_distrib, e, sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  have upper (x : Cube U) : ∑ i, g i x ≤ R + R := by
    unfold g
    rw [sum_add_distrib]
    exact add_le_add (box x false) (box x true)
  have h := sum_le_sum (s := univ) fun x _ => upper x
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at h
  simp_rw [total, ← mul_sum] at h
  have pos : 0 < (Fintype.card (Cube U) : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith only [le_of_mul_le_mul_left h pos]

/-- The peak global load t² bounds each local incident sum. The box
hypothesis uses one common output sign and the actual terminal assignments. -/
theorem network (ab : ∀ i, a i ≠ b i) (R t : ℝ) (ht : 0 ≤ t)
    (box : ∀ (x : Cube U) (s : Bool), ∑ i, p i (xor (x (a i)) (x (b i))) s ≤ R)
    (v : C → E → ℝ) (cert : ∀ i, Certified incident (v i) (cost (p i)))
    (loads : ∀ i j, ∀ y : E → ℝ, (∀ e, ¬ incident j e → y e = 0) →
      (∀ e, incident j e → y e = v i e) → ∑ e, y e ^ 2 ≤ t^2)
    (pos : 0 < ∑ i, ∑ e, v i e ^ 2) :
    16/9 ≤ 4 * t^2 * R^2 / (∑ i, ∑ e, v i e ^ 2)^2 := by
  have h := sum_le_sum (s := univ) fun i _ => cert i (v i) t ht (loads i)
  simp_rw [← sq, ← mul_sum, ← sum_mul, ← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (average a b p ab R box) (by norm_num)) ht)
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) pos.le) h' 2
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  linarith only [hh]

/-- Price of parity bias given the normalized magnitude of the direct edge. -/
def price (x : ℝ) : ℝ := if x ≤ 1/2 then 1/3 else max (5/12) (2*x/3)

/-- Two adjacent direct edges draw from a single bit load. -/
theorem pair (x y : ℝ) (h : x^2 + y^2 ≤ 1) : price x + price y ≤ 1 := by
  have hx : x ≤ 1 := by nlinarith [sq_nonneg (x-1),sq_nonneg y]
  have hy : y ≤ 1 := by nlinarith [sq_nonneg (y-1),sq_nonneg x]
  by_cases u : x ≤ 1/2
  · rw [price, if_pos u, price]
    split
    · norm_num
    · rw [max_def]
      split <;> linarith
  by_cases v : y ≤ 1/2
  · rw [price, if_neg u, price, if_pos v, max_def]
    split <;> linarith
  have sx : x ≤ 7/8 := by nlinarith [sq_nonneg (x-7/8),sq_nonneg (y-1/2)]
  have sy : y ≤ 7/8 := by nlinarith [sq_nonneg (y-7/8),sq_nonneg (x-1/2)]
  have both : x+y ≤ 3/2 := by nlinarith [sq_nonneg (x-3/4),sq_nonneg (y-3/4)]
  rw [price, if_neg u, price, if_neg v]
  simp only [max_def]
  split_ifs <;> linarith

/-- The total unspent bias covers the cost of reversing one least
expensive parity. Apply this separately to each output sign. -/
theorem cycle_budget (succ : Equiv.Perm C) (x bias : C → ℝ) (m : ℝ)
    (size : 4 ≤ Fintype.card C) (hm : 0 ≤ m) (lower : ∀ i, m ≤ bias i)
    (load : ∀ i, (x i)^2 + (x (succ i))^2 ≤ 1) :
    ∑ i, price (x i) * bias i ≤ (∑ i, bias i) - 2*m := by
  have total := sum_le_sum (s := univ) fun i _ => pair _ _ (load i)
  have perm : ∑ i, price (x (succ i)) = ∑ i, price (x i) :=
    Equiv.sum_comp succ (fun i => price (x i))
  rw [sum_add_distrib, perm, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  have count : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast size
  have slack : 2 ≤ ∑ i, (1 - price (x i)) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith
  have each (i : C) : (1 - price (x i))*m ≤ bias i - price (x i)*bias i := by
    have nn : 0 ≤ price (x (succ i)) := by
      unfold price
      split
      · norm_num
      · exact le_trans (by norm_num : (0:ℝ) ≤ 5/12) (le_max_left _ _)
    have cap := pair _ _ (load i)
    have h := mul_le_mul_of_nonneg_left (lower i) (show 0 ≤ 1-price (x i) by linarith)
    linarith only [h]
  have all := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_sub_distrib, ← sum_mul] at all
  linarith only [all, mul_le_mul_of_nonneg_right slack hm]


/-- Midpoint work balance for a single normal mode. -/
theorem midpoint (q q' v v' dt k drag force m : ℝ)
    (hm : v' + v = 2*m) (hq : q' - q = dt*m)
    (hv : v' - v = dt * (force - k*(q'+q)/2 - drag*m)) :
    (v'^2 + k*q'^2 - (v^2 + k*q^2))/2 = dt*(m*force - drag*m^2) := by
  calc
    _ = ((v'-v)*(v'+v) + k*(q'-q)*(q'+q))/2 := by ring
    _ = _ := by rw [hm,hq,hv]; ring

end
end OpenRecursion.Math.LatticeBound
