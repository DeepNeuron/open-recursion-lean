import OpenRecursionMath.GlueSupport
import OpenRecursionMath.GlueProfiles

namespace OpenRecursion.Math.Glue
open Finset
noncomputable section
abbrev Port := Fin 2
def terminal (k : Port) : Site := ⟨k.val,by omega⟩
def fan (k : Port) (j : Col) : Bool := j != 0 && inc (terminal k) j
def spoke (z : X) (k : Port) := square z (fan k)

variable {I : Type} [Fintype I]
def common (x : I → X) (k : Port) := (∑ i, x i 0)^2 + ∑ i, spoke (x i) k
def L (x : I → X) := (∑ i, P (x i)) + ∑ k, √(common x k)
def eval (b x : I → X) := ∑ i, ip (b i) (x i)

def Rep (f : (I → X) → ℝ) := ∃ b, ∀ x, eval b x = f x
def Minor (z : I → X) (f : (I → X) → ℝ) := ∃ b, eval b z = f z ∧ ∀ x, eval b x ≤ f x

theorem coord (i : I) (j : Col) : Rep (fun x : I → X => x i j) := by
  classical
  refine ⟨fun a => if a = i then unit j else 0,fun x => ?_⟩
  unfold eval
  rw [sum_eq_single i]
  · simp [ip_unit]
  · intro b _ ne; simp [ne,ip]
  · simp

theorem rep_sum {J : Type} [Fintype J] {f : J → (I → X) → ℝ}
    (h : ∀ j, Rep (f j)) : Rep (fun x => ∑ j, f j x) := by
  unfold Rep at h
  choose b hb using h
  refine ⟨fun i k => ∑ j, b j i k,fun x => ?_⟩
  simp_rw [← hb]
  unfold eval ip
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset J))]
  apply sum_congr rfl; intro i _
  rw [sum_comm]

theorem rep_mul {f : (I → X) → ℝ} (h : Rep f) (c : ℝ) : Rep (fun x => c * f x) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun i => c • b i,fun x => ?_⟩
  dsimp only
  rw [← hb]
  simp [eval,ip,mul_assoc,mul_sum]

theorem rep_filter (i : I) (j : Col) (f : Col → Bool) :
    Rep (fun x : I → X => if f j then x i j else 0) := by
  cases e : f j
  · exact ⟨0,fun x => by simp [eval,ip]⟩
  · exact coord i j

theorem minor_sum {J : Type} [Fintype J] {f : J → (I → X) → ℝ} {z : I → X}
    (h : ∀ j, Minor z (f j)) : Minor z (fun x => ∑ j, f j x) := by
  unfold Minor at h
  choose b hb using h
  obtain ⟨a,ha⟩ := rep_sum (f := fun j x => eval (b j) x) (fun j => ⟨_,fun _ => rfl⟩)
  refine ⟨a,?_,fun x => ?_⟩
  · rw [ha]; exact sum_congr rfl (fun j _ => (hb j).1)
  rw [ha]; exact sum_le_sum (fun j _ => (hb j).2 x)

theorem minor_root {J : Type} [Fintype J] (z : I → X) (g : J → (I → X) → ℝ)
    (h : ∀ j, Rep (g j)) : Minor z (fun x => √(∑ j, g j x ^ 2)) := by
  let a := √(∑ j, g j z ^ 2)
  have sq : a^2 = ∑ j, g j z ^ 2 := Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  obtain ⟨b,hb⟩ := rep_sum (f := fun j x => g j z * g j x) (fun j => rep_mul (h j) _)
  obtain ⟨c,hc⟩ := rep_mul (f := fun x => ∑ j, g j z * g j x) ⟨b,hb⟩ a⁻¹
  refine ⟨c,?_,fun x => ?_⟩
  · rw [hc]; simp_rw [← pow_two]
    change a⁻¹ * _ = a
    rw [← sq]
    by_cases e : a = 0
    · simp [e]
    field_simp; ring
  simp only [hc,← div_eq_inv_mul]
  rcases (Real.sqrt_nonneg (∑ j, g j z ^ 2)).eq_or_lt with e|e
  · change 0 = a at e
    rw [← e,div_zero]; exact Real.sqrt_nonneg _
  rw [div_le_iff₀ e]
  have t := sum_mul_sq_le_sq_mul_sq univ (fun j => g j z) (fun j => g j x)
  have u : 0 ≤ ∑ j, g j x ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt u,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_comm]
  exact t

def portEntry (k : Port) : Option (I × Col) → (I → X) → ℝ
  | none, x => ∑ i, x i 0
  | some (i,j), x => if fan k j then x i j else 0

theorem dual (z : I → X) : Minor z L := by
  have pr (i : I) (r : Leaf) : Minor z (fun x => √(square (x i) (inc (site r)))) := by
    simpa only [square,ite_pow,show (0:ℝ)^2 = 0 by norm_num] using
      minor_root z (fun j x => if inc (site r) j then x i j else 0)
        (fun j => rep_filter i j _)
  have term (k : Port) : Minor z (fun x => √(common x k)) := by
    have h (a : Option (I × Col)) : Rep (portEntry k a) := by
      cases a with
      | none => exact rep_sum (f := fun i x => x i 0) (fun i => coord i _)
      | some a => exact rep_filter a.1 a.2 _
    simpa only [common,spoke,square,Fintype.sum_option,Fintype.sum_prod_type,
      portEntry,ite_pow,show (0:ℝ)^2 = 0 by norm_num] using minor_root z _ h
  obtain ⟨a,az,al⟩ := minor_sum (f := fun i x => P (x i)) (fun i =>
    minor_sum (f := fun r x => √(square (x i) (inc (site r)))) (pr i))
  obtain ⟨b,bz,bl⟩ := minor_sum (f := fun k x => √(common x k)) term
  have e (x) : eval (a+b) x = eval a x + eval b x := by
    simp [eval,ip,add_mul,sum_add_distrib]
  exact ⟨a+b,by rw [e,az,bz]; rfl,fun x => by rw [e]; exact add_le_add (al x) (bl x)⟩

end
end OpenRecursion.Math.Glue
