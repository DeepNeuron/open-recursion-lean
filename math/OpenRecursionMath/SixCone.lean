import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact tangent-cone certificates. It suffices to cover supports, not to
trust either an adjacency test or a list of extreme points. -/
namespace OpenRecursion.Math.Six
open Finset
abbrev Col := Fin 16
abbrev Z := Col → ℤ
abbrev X := Col → ℝ
def dot (a b : Z) : ℤ := ∑ i, a i * b i
noncomputable def liftZ (a : Z) : X := fun i => a i
noncomputable def ip (a b : X) : ℝ := ∑ i, a i * b i
theorem dot_cast (a b : Z) : (dot a b : ℝ) = ip (liftZ a) (liftZ b) := by
  simp [ip, dot, liftZ]
theorem ip_sub (a x y : X) : ip a (x-y) = ip a x - ip a y := by
  simp [ip, mul_sub, sum_sub_distrib]
theorem ip_mul (a x : X) (t : ℝ) : ip a (t • x) = t * ip a x := by
  simp [ip, mul_sum, mul_left_comm]
theorem ip_symm (a x : X) : ip a x = ip x a := by simp [ip, mul_comm]
def admiss (A : List Z) (x : X) := ∀ a ∈ A, 0 ≤ ip (liftZ a) x
def within (A : List Z) (r x : X) :=
  ∀ a ∈ A, 0 < ip (liftZ a) r → 0 < ip (liftZ a) x
def spans (A : List Z) := ∀ x : X, (∀ a ∈ A, ip (liftZ a) x = 0) → x = 0
def good (A : List Z) (r : Z) := admiss A (liftZ r) ∧ liftZ r ≠ 0
def covers (A R : List Z) := ∀ x : X, admiss A x → x ≠ 0 →
  ∃ r ∈ R, good A r ∧ within A (liftZ r) x

theorem live {A : List Z} (sp : spans A) {x : X} (hx : admiss A x) (hn : x ≠ 0) :
    ∃ a ∈ A, 0 < ip (liftZ a) x := by
  by_contra! bad
  exact hn (sp x fun a ha => le_antisymm (bad a ha) (hx a ha))

/-- Peel one generator until another contact becomes tight. -/
theorem ascend {A R : List Z} (sp : spans A) (cov : covers A R)
    (x b : X) (hx : admiss A x) (nx : x ≠ 0) (hb : 0 ≤ ip b x) :
    ∃ r ∈ R, good A r ∧ within A (liftZ r) x ∧ 0 ≤ ip b (liftZ r) ∧ (0 < ip b x → 0 < ip b (liftZ r)) := by
  classical
  let S (y : X) := A.toFinset.filter (fun a => 0 < ip (liftZ a) y)
  have mem (y : X) (a : Z) : a ∈ S y ↔ a ∈ A ∧ 0 < ip (liftZ a) y := by simp [S]
  suffices ∀ u : Finset Z, ∀ y : X, S y = u → admiss A y → y ≠ 0 → 0 ≤ ip b y →
      ∃ r ∈ R, good A r ∧ within A (liftZ r) y ∧ 0 ≤ ip b (liftZ r) ∧ (0 < ip b y → 0 < ip b (liftZ r)) from
    this _ x rfl hx nx hb
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro y hy gy ny bypos
    obtain ⟨r,hr,gr,wy⟩ := cov y gy ny
    by_cases br : 0 ≤ ip b (liftZ r) ∧ (0 < ip b y → 0 < ip b (liftZ r))
    · exact ⟨r,hr,gr,wy,br⟩
    obtain ⟨a,ha,hra⟩ := live sp gr.1 gr.2
    let ratio (i : Z) := ip (liftZ i) y / ip (liftZ i) (liftZ r)
    obtain ⟨m,hm,least⟩ := exists_min_image (S (liftZ r)) ratio ⟨a,(mem _ a).mpr ⟨ha,hra⟩⟩
    obtain ⟨ma,mr⟩ := (mem _ m).mp hm
    have tp : 0 < ratio m := div_pos (wy m ma mr) mr
    let z := y - ratio m • liftZ r
    have drop (i : Z) : ip (liftZ i) z = ip (liftZ i) y - ratio m * ip (liftZ i) (liftZ r) := by
      unfold z; rw [ip_sub, ip_mul]
    have wz : within A z y := by
      intro i hi h
      rw [drop] at h
      exact lt_of_lt_of_le h (sub_le_self _ (mul_nonneg tp.le (gr.1 i hi)))
    have gz : admiss A z := by
      intro i hi
      rw [drop,sub_nonneg]
      rcases (gr.1 i hi).eq_or_lt with h|h
      · rw [← h,mul_zero]; exact gy i hi
      exact (le_div_iff₀ h).mp (least i ((mem _ i).mpr ⟨hi,h⟩))
    have smaller : S z ⊂ u := by
      rw [← hy]
      refine ⟨fun i hi => ?_, fun h => ?_⟩
      · obtain ⟨ai,p⟩ := (mem _ i).mp hi
        exact (mem _ i).mpr ⟨ai,wz i ai p⟩
      have q := ((mem _ m).mp (h ((mem _ m).mpr ⟨ma,wy m ma mr⟩))).2
      rw [drop, show ratio m * _ = ip (liftZ m) y from div_mul_cancel₀ _ mr.ne',sub_self] at q
      exact lt_irrefl _ q
    have bz : 0 < ip b z := by
      unfold z
      rw [ip_sub,ip_mul]
      apply sub_pos.mpr
      by_cases h : 0 ≤ ip b (liftZ r)
      · have v := _root_.not_imp.mp (fun a => br ⟨h,a⟩)
        exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt v.2)) v.1
      exact lt_of_lt_of_le (mul_neg_of_pos_of_neg tp (lt_of_not_ge h)) bypos
    obtain ⟨v,hv,gv,wv,bv,bv2⟩ := ih _ smaller z rfl gz (by intro he; simp [he,ip] at bz) bz.le
    exact ⟨v,hv,gv,fun i hi p => wz i hi (wv i hi p),bv,fun _ => bv2 bz⟩

/-- Cutting through a face needs only an output direction supported in
the union of the two old supports and zero on the new row. -/
theorem cut {A R T : List Z} (sp : spans A) (cov : covers A R) (h : Z)
    (keep : ∀ r ∈ R, 0 ≤ dot h r → r ∈ T)
    (cross : ∀ p ∈ R, 0 < dot h p → ∀ n ∈ R, dot h n < 0 →
      ∃ r ∈ T, good (h::A) r ∧ dot h r = 0 ∧
      ∀ a ∈ A, 0 < dot a r → 0 < dot a p ∨ 0 < dot a n) :
    covers (h::A) T := by
  intro x hx nx
  have ax : admiss A x := fun a ha => hx a (List.mem_cons_of_mem _ ha)
  have hx' := hx h (by simp)
  have save (r : Z) (hr : r ∈ R) (gr : good A r) (wr : within A (liftZ r) x)
      (v : 0 ≤ ip (liftZ h) (liftZ r)) (q : 0 < ip (liftZ h) (liftZ r) → 0 < ip (liftZ h) x) :
      ∃ t ∈ T, good (h::A) t ∧ within (h::A) (liftZ t) x := by
    have u := v
    rw [← dot_cast] at u
    refine ⟨r,keep r hr (by exact_mod_cast u),⟨?_,gr.2⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|j
      · exact v
      exact gr.1 a j
    intro a ha
    rcases List.mem_cons.mp ha with rfl|j
    · exact q
    exact wr a j
  obtain ⟨p,hp,gp,wp,bp,_⟩ := ascend sp cov x (liftZ h) ax nx hx'
  by_cases xp : 0 < ip (liftZ h) x
  · exact save p hp gp wp bp (fun _ => xp)
  have neg (y : X) : ip (-liftZ h) y = -ip (liftZ h) y := by simp [ip, sum_neg_distrib]
  obtain ⟨n,hn,gn,wn,bn,_⟩ := ascend sp cov x (-liftZ h) ax nx (by rw [neg]; exact neg_nonneg.mpr (le_of_not_gt xp))
  rw [neg, neg_nonneg] at bn
  rcases bp.eq_or_lt with bp'|bp'
  · exact save p hp gp wp bp (fun h => False.elim ((ne_of_lt h) bp'))
  rcases bn.eq_or_lt with bn'|bn'
  · exact save n hn gn wn bn'.ge (fun h => False.elim ((ne_of_gt h) bn'))
  rw [← dot_cast] at bp' bn'
  obtain ⟨v,hv,gv,z,w⟩ := cross p hp (by exact_mod_cast bp') n hn (by exact_mod_cast bn')
  refine ⟨v,hv,gv,?_⟩
  intro a ha va
  rw [← dot_cast] at va
  rcases List.mem_cons.mp ha with rfl|j
  · simp [z] at va
  rcases w a j (by exact_mod_cast va) with t|t
  · apply wp a j; rw [← dot_cast]; exact_mod_cast t
  apply wn a j; rw [← dot_cast]; exact_mod_cast t

end OpenRecursion.Math.Six
