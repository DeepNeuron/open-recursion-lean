import OpenRecursionMath.GlueBalance
namespace OpenRecursion.Math.Glue
open Finset
noncomputable section

abbrev Input := Site → Bool
def value (z : X) := Six.value (forget z)
def fiber (b : Bool) := (univ : Finset Input).filter fun t => t 0 = false ∧ t 1 = b

theorem inhabited (b) : (fiber b).Nonempty := by
  refine ⟨fun i => if i = 1 then b else false,?_⟩
  simp [fiber]

def upper (z : X) (b : Bool) := (fiber b).sup' (inhabited b) (value z)
def lower (z : X) (b : Bool) := (fiber b).inf' (inhabited b) (value z)
def radius (z : X) (b : Bool) := (upper z b - lower z b)/2

variable {I : Type} [Fintype I]

/-- All pages receive the same two physical terminal signs. -/
def Bounded (x : I → X) := ∀ t : I → Input,
  (∀ i j, t i 0 = t j 0 ∧ t i 1 = t j 1) → |∑ i, value (x i) (t i)| ≤ 1

theorem extremes {x : I → X} (h : Bounded x) (b) :
    (∑ i, upper (x i) b) ≤ 1 ∧ -1 ≤ (∑ i, lower (x i) b) := by
  have compat (t : I → Input) (ht : ∀ i, t i ∈ fiber b) :
      ∀ i j, t i 0 = t j 0 ∧ t i 1 = t j 1 := by
    simp only [fiber,mem_filter] at ht
    exact fun i j => ⟨(ht i).2.1.trans (ht j).2.1.symm,(ht i).2.2.trans (ht j).2.2.symm⟩
  constructor
  · have e (i) := exists_max_image (fiber b) (value (x i)) (inhabited b)
    choose t ht m using e
    exact le_trans (sum_le_sum fun i _ => sup'_le _ _ (m i)) (abs_le.mp (h t (compat t ht))).2
  have e (i) := exists_min_image (fiber b) (value (x i)) (inhabited b)
  choose t ht m using e
  exact le_trans (abs_le.mp (h t (compat t ht))).1 (sum_le_sum fun i _ => le_inf' _ _ (m i))

def normalize (t : Input) : Input := fun i => t i ^^ t 0
def side (t : Input) := t 1 ^^ t 0

theorem conditional (z) (t : Input) :
    lower z (side t) ≤ value z t ∧ value z t ≤ upper z (side t) := by
  have m : normalize t ∈ fiber (side t) := by simp [fiber,normalize,side]
  have eq : ∀ t, Six.row (normalize t) false = Six.row t false := by native_decide
  have e := congrArg (fun r => Six.ip (Six.liftZ r) (forget z)) (eq t)
  simp only [Six.eval_row,show Walsh.sign false = 1 by rfl,one_mul] at e
  unfold value
  rw [← e]
  exact ⟨inf'_le _ m,le_sup' _ m⟩

variable [Nonempty I]
/-- Pad each sector interval to obtain an exact partition of [-1,1]. -/
theorem allocate {x : I → X} (h : Bounded x) (b : Bool) :
    ∃ r m : I → ℝ, (∑ i, r i) = 1 ∧ (∑ i, m i) = 0 ∧
      ∀ i, 0 ≤ r i ∧ radius (x i) b ≤ r i ∧
        ∀ t, side t = b → |value (x i) t - m i| ≤ r i := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  let u (i) := upper (x i) b + if i = a then 1 - ∑ j, upper (x j) b else 0
  let l (i) := lower (x i) b - if i = a then 1 + ∑ j, lower (x j) b else 0
  have su : ∑ i, u i = 1 := by simp [u,sum_add_distrib]
  have sl : ∑ i, l i = -1 := by simp [l,sum_sub_distrib]
  refine ⟨fun i => (u i - l i)/2, fun i => (u i + l i)/2, ?_,?_,fun i => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,su,sl]; norm_num
  · simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,su,sl]; norm_num
  obtain ⟨up,lo⟩ := extremes h b
  have u1 : upper (x i) b ≤ u i := by unfold u; split <;> linarith
  have l1 : l i ≤ lower (x i) b := by unfold l; split <;> linarith
  have lu : lower (x i) b ≤ upper (x i) b := by
    obtain ⟨t,ht⟩ := inhabited b
    exact (inf'_le _ ht).trans (le_sup' _ ht)
  dsimp only
  refine ⟨div_nonneg (sub_nonneg.mpr (l1.trans (lu.trans u1))) (by norm_num),
    div_le_div_of_nonneg_right (sub_le_sub u1 l1) (by norm_num),fun t et => ?_⟩
  have e := conditional (x i) t
  rw [et] at e
  obtain ⟨ep,eq⟩ := e
  have x1 := l1.trans ep
  have x2 := eq.trans u1
  have interval (p q v : ℝ) (e1 : p ≤ v) (e2 : v ≤ q) : |v - (q+p)/2| ≤ (q-p)/2 := by
    rw [abs_le]; constructor <;> linarith only [e1,e2]
  exact interval _ _ _ x1 x2

def adjust (z : X) (u v a b : ℝ) : X :=
  fun j => if j = 0 then z j - (a-b)/2 else if j = 15 then z j - (a+b)/2
           else if j = 16 then (u-v)/2 else z j

theorem adjust_box {z : X} {u v a b : ℝ}
    (hu : ∀ t, side t = false → |value z t - a| ≤ u)
    (hv : ∀ t, side t = true → |value z t - b| ≤ v) :
    Budget ((u+v)/2) (adjust z u v a b) := by
  intro r hr
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  generalize (fun i : Site => i.val ≠ 0 && k.val.testBit i.val) = t
  generalize k.val.testBit 0 = s
  have e : adjust z u v a b = z + (-(a-b)/2) • unit 0 + (-(a+b)/2) • unit 15 +
      ((u-v)/2-z 16) • unit 16 := by
    funext i
    by_cases h0 : i = 0
    · subst i; simp [adjust,unit]; ring
    by_cases h1 : i = 15
    · subst i; simp [adjust,unit]; ring
    by_cases h2 : i = 16
    · subst i; simp [adjust,unit]
    simp [adjust,unit,h0,h1,h2]
  have er : ∀ t s, row t s 0 = row t s 15 * sector t ∧
      row t s 15 = (if s then -1 else 1) ∧ row t s 16 = -sector t ∧
      sector t = (if side t then -1 else 1) := by native_decide
  obtain ⟨r0,r15,r16,st⟩ := er t s
  have aux (i) : ip (liftZ (row t s)) (unit i) = (row t s i : ℝ) := by rw [ip_symm,ip_unit]; rfl
  rw [e,ip_add,ip_add,ip_add,row_spec,ip_mul,ip_mul,ip_mul,aux,aux,aux,r0,r15,r16,st]
  unfold value at hu hv
  cases d : side t
  · have w := abs_le.mp (hu t d)
    cases s <;> norm_num [Walsh.sign] <;> linarith
  · have w := abs_le.mp (hv t d)
    cases s <;> norm_num [Walsh.sign] <;> linarith

end
end OpenRecursion.Math.Glue
