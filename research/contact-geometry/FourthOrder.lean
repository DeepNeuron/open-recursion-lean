import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Direct eight-bit calculation. Vertices are the integers 0,...,255, with
least-significant bit first. No native evaluation or external tables. -/
namespace FourthOrder
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def cube := List.range 256
def bits : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]
def x (z i : Nat) : ℤ := if z.testBit i then -1 else 1
def F (z : Nat) : ℤ :=
  x z 0 * x z 1 + x z 2 * x z 3 + x z 4 * x z 5 + x z 6 * x z 7
def H (z : Nat) : ℤ := x z 0 * x z 3 - x z 1 * x z 2
noncomputable def value (t : ℝ) (z : Nat) := ((F z : ℝ) + t * (H z : ℝ)) / 4

def isum (a : Nat → ℤ) : List Nat → ℤ
  | [] => 0
  | z :: zs => a z + isum a zs
def total (a : Nat → ℝ) : List Nat → ℝ
  | [] => 0
  | z :: zs => a z + total a zs
def gram (a b : Nat → ℤ) :=
  (isum (fun z => a z ^ 2) cube, isum (fun z => a z * b z) cube,
   isum (fun z => b z ^ 2) cube)
def diff (a : Nat → ℤ) (m z : Nat) := a z - a (z ^^^ m)

theorem vertexData :
    isum F cube = 0 ∧ isum H cube = 0 ∧ gram F H = (1024, 0, 512) := by
  decide +kernel

theorem edgeData :
    bits.all (fun m => decide (gram (diff F m) (diff H m) =
      (1024, 0, if m < 16 then 1024 else 0))) = true := by
  decide +kernel

theorem endpointData :
    (cube.filter fun z => decide (F z = 4 ∨ F z = -4)).length = 32 ∧
    (cube.all fun z => decide
      (-4 ≤ F z + H z ∧ F z + H z ≤ 4 ∧ -4 ≤ F z - H z ∧ F z - H z ≤ 4)) = true := by
  decide +kernel

theorem feasible (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1) {z : Nat} (hz : z ∈ cube) :
    (-1 ≤ value t z ∧ value t z ≤ 1) ∧
    ((value 0 z = 1 ∨ value 0 z = -1) → value t z = value 0 z) := by
  have h := List.all_eq_true.mp endpointData.2 z hz
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true h
  have p : (-4 : ℝ) ≤ (F z : ℝ) + (H z : ℝ) := by exact_mod_cast h1
  have q : (F z : ℝ) + (H z : ℝ) ≤ 4 := by exact_mod_cast h2
  have r : (-4 : ℝ) ≤ (F z : ℝ) - (H z : ℝ) := by exact_mod_cast h3
  have s : (F z : ℝ) - (H z : ℝ) ≤ 4 := by exact_mod_cast h4
  have a : 0 ≤ 1 + t := by linarith
  have b : 0 ≤ 1 - t := by linarith
  unfold value
  constructor
  · constructor
    · linarith [mul_le_mul_of_nonneg_left p a, mul_le_mul_of_nonneg_left r b]
    · linarith [mul_le_mul_of_nonneg_left q a, mul_le_mul_of_nonneg_left s b]
  · intro hc
    have zero : (H z : ℝ) = 0 := by rcases hc with hc | hc <;> linarith
    rw [zero]
    ring

theorem linearSum (a b : Nat → ℤ) (t : ℝ) (l : List Nat) :
    total (fun z => ((a z : ℝ) + t * (b z : ℝ)) / 4) l =
    ((isum a l : ℝ) + t * (isum b l : ℝ)) / 4 := by
  induction l with
  | nil => simp [isum, total]
  | cons z zs ih =>
    simp only [total, isum, ih, Int.cast_add]
    ring

theorem squareSum (a b : Nat → ℤ) (t : ℝ) (l : List Nat) :
    total (fun z => (((a z : ℝ) + t * (b z : ℝ)) / 4)^2) l =
    ((isum (fun z => a z ^ 2) l : ℝ) + 2*t*(isum (fun z => a z*b z) l : ℝ)
    + t^2*(isum (fun z => b z ^ 2) l : ℝ)) / 16 := by
  induction l with
  | nil => simp [isum, total]
  | cons z zs ih =>
    simp only [total, isum, ih, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring

noncomputable def mean (t : ℝ) := total (value t) cube / 256
noncomputable def variance (t : ℝ) := total (fun z => (value t z)^2) cube / 256 - (mean t)^2
noncomputable def influence (t : ℝ) (m : Nat) :=
  total (fun z => (value t z - value t (z ^^^ m))^2) cube / 1024

theorem zeroMean (t : ℝ) : mean t = 0 := by
  unfold mean value
  rw [linearSum, vertexData.1, vertexData.2.1]
  norm_num

theorem varianceFormula (t : ℝ) : variance t = (2 + t^2) / 8 := by
  have h := vertexData.2.2
  simp only [gram, Prod.mk.injEq] at h
  unfold variance
  rw [zeroMean]
  unfold value
  rw [squareSum, h.1, h.2.1, h.2.2]
  push_cast
  ring

theorem influenceFormula (t : ℝ) {m : Nat} (hm : m ∈ bits) :
    influence t m = if m < 16 then (1 + t^2)/16 else 1/16 := by
  have h := of_decide_eq_true (List.all_eq_true.mp edgeData m hm)
  simp only [gram, Prod.mk.injEq] at h
  have he : (fun z => (value t z - value t (z ^^^ m))^2) =
      (fun z => (((diff F m z : ℝ) + t*(diff H m z : ℝ))/4)^2) := by
    funext z
    simp only [value, diff, Int.cast_sub]
    ring
  unfold influence
  rw [he, squareSum, h.1, h.2.1, h.2.2]
  by_cases hl : m < 16
  · rw [if_pos hl, if_pos hl]
    push_cast
    ring
  · rw [if_neg hl, if_neg hl]
    push_cast
    ring

theorem maximum (t : ℝ) :
    influence t 1 = (1 + t^2)/16 ∧ ∀ m ∈ bits, influence t m ≤ influence t 1 := by
  have h : influence t 1 = (1 + t^2)/16 := by
    rw [influenceFormula t (show 1 ∈ bits by decide), if_pos (by decide)]
  refine ⟨h, ?_⟩
  intro m hm
  rw [influenceFormula t hm, h]
  split
  · exact le_rfl
  · linarith [sq_nonneg t]

-- The preceding theorem certifies that bit 1 attains the maximum for all t.
noncomputable def ratio (t : ℝ) := 4 * influence t 1 / (variance t)^2

theorem quarticIdentity (t : ℝ) :
    4 - ratio t = t^4 / (1 + t^2/2)^2 := by
  unfold ratio
  rw [(maximum t).1, varianceFormula]
  have a : 0 < 2 + t^2 := by positivity
  have b : 0 < 1 + t^2/2 := by positivity
  field_simp [ne_of_gt a, ne_of_gt b]
  ring

theorem endpointRatio : ratio 1 = 32/9 := by
  have h := quarticIdentity 1
  norm_num at h ⊢
  linarith

theorem fourthOrderEscape (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1) (ht : t ≠ 0) :
    (∀ z ∈ cube, (-1 ≤ value t z ∧ value t z ≤ 1) ∧
      ((value 0 z = 1 ∨ value 0 z = -1) → value t z = value 0 z)) ∧
    ratio 0 - ratio t = t^4 / (1 + t^2/2)^2 ∧ ratio t < ratio 0 := by
  have h0 : ratio 0 = 4 := by
    have h := quarticIdentity 0
    norm_num at h
    linarith
  have hpos : 0 < t^4 / (1 + t^2/2)^2 := by positivity
  refine ⟨fun _ hz => feasible t lo hi hz, ?_, ?_⟩
  · rw [h0, quarticIdentity]
  · linarith [quarticIdentity t]

#print axioms FourthOrder.endpointData
#print axioms FourthOrder.vertexData
#print axioms FourthOrder.edgeData
#print axioms FourthOrder.maximum
#print axioms FourthOrder.varianceFormula
#print axioms FourthOrder.endpointRatio
#print axioms FourthOrder.fourthOrderEscape
end FourthOrder
