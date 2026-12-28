import OpenRecursionMath.SharedTriangles

/-! A selector activates three distinct edges in each normalized book,
fan and tetrahedral layout. Orthogonality then forces a contact, even
when the signs of the individual channel products are arbitrary. -/
namespace OpenRecursion.Math.SharedTriangles
open Finset Walsh Coherence
noncomputable section

structure Net where
  x : Face
  y : Face
  z : Face

def Legal (n : Net) : Prop := Proper n.x ∧ Proper n.y ∧ Proper n.z
instance (n : Net) : Decidable (Legal n) := by unfold Legal Proper; infer_instance

def Good (n : Net) (s : Cube Site) (i j k : Fin 3) : Prop :=
  active n.x s i ∧ active n.y s j ∧ active n.z s k ∧
  edge n.x i ≠ edge n.y j ∧ edge n.x i ≠ edge n.z k ∧ edge n.y j ≠ edge n.z k
instance (n : Net) (s : Cube Site) (i j k : Fin 3) : Decidable (Good n s i j k) := by
  unfold Good
  infer_instance

def Ready (n : Net) : Prop := Legal n ∧ ∃ s i j k, Good n s i j k
private def sel (a b c d e : Bool) : Cube Site
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

-- Normalize the first request at each site by swapping its two channels.
-- Only the relative requests at subsequent occurrences matter.
def book (a b c d : Bool) : Net :=
  ⟨⟨1,2,false,false,false⟩, ⟨1,3,a,b,false⟩, ⟨1,4,c,d,false⟩⟩

set_option maxHeartbeats 1500000 in
theorem book_ready : ∀ a b c d, Ready (book a b c d) := by
  have h : ∀ a b c d,
      Good (book a b c d) (sel false false false false false) 0 0 0 ∨
      Good (book a b c d) (sel false true false false false) 1 0 0 ∨
      Good (book a b c d) (sel false false false false false) 0 0 1 ∨
      Good (book a b c d) (sel false false false false false) 0 1 0 ∨
      Good (book a b c d) (sel false false false false true) 0 0 2 ∨
      Good (book a b c d) (sel false false false true false) 0 2 0 := by decide
  intro a b c d
  have p : ∀ a b c d, Legal (book a b c d) := by decide
  refine ⟨p a b c d, ?_⟩
  rcases h a b c d with g | g | g | g | g | g <;> exact ⟨_,_,_,_,g⟩

def fan (a b c d : Bool) : Net :=
  ⟨⟨1,2,false,false,false⟩, ⟨2,3,a,b,false⟩, ⟨3,4,c,d,false⟩⟩

set_option maxHeartbeats 1500000 in
theorem fan_ready : ∀ a b c d, Ready (fan a b c d) := by
  have h : ∀ a b c d,
      Good (fan a b c d) (sel false false false false false) 0 0 0 ∨
      Good (fan a b c d) (sel false false false true false) 0 2 0 ∨
      Good (fan a b c d) (sel false true true false false) 1 0 0 ∨
      Good (fan a b c d) (sel true false false true false) 0 2 0 := by decide
  intro a b c d
  have p : ∀ a b c d, Legal (fan a b c d) := by decide
  refine ⟨p a b c d, ?_⟩
  rcases h a b c d with g | g | g | g <;> exact ⟨_,_,_,_,g⟩

def tet (a b c d e : Bool) : Net :=
  ⟨⟨1,2,false,false,false⟩, ⟨2,3,a,b,false⟩, ⟨3,1,c,d,e⟩⟩

set_option maxHeartbeats 1500000 in
theorem tet_ready : ∀ a b c d e, Ready (tet a b c d e) := by
  have h : ∀ a b c d e,
      Good (tet a b c d e) (sel false false false false false) 0 0 0 ∨
      Good (tet a b c d e) (sel false false false false false) 0 0 1 ∨
      Good (tet a b c d e) (sel false false false false false) 0 0 2 ∨
      Good (tet a b c d e) (sel false true true false false) 1 0 0 ∨
      Good (tet a b c d e) (sel false true true false false) 1 0 1 ∨
      Good (tet a b c d e) (sel true false true false false) 2 0 0 ∨
      Good (tet a b c d e) (sel true false true false false) 2 0 1 ∨
      Good (tet a b c d e) (sel false true false false false) 1 0 0 ∨
      Good (tet a b c d e) (sel true false false false false) 0 0 1 := by decide
  intro a b c d e
  have p : ∀ a b c d e, Legal (tet a b c d e) := by decide
  refine ⟨p a b c d e, ?_⟩
  rcases h a b c d e with g | g | g | g | g | g | g | g | g <;> exact ⟨_,_,_,_,g⟩

private lemma unit (b : Bool) (e : Finset Site) (x : Cube Site) :
    sign b * chi e x = 1 ∨ sign b * chi e x = -1 := by
  have h : chi e x * chi e x = 1 := by
    unfold chi
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by rcases sign_cases (x i) with hi | hi <;> rw [hi] <;> norm_num
  have h' : (sign b * chi e x)^2 = 1 := by
    rw [mul_pow, sq (chi e x), h]
    rcases sign_cases b with hb | hb <;> rw [hb] <;> norm_num
  exact sq_eq_one_iff.mp h'

private lemma align (a b c : Finset Site) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (i j k : Bool) : ∃ x, sign i * chi a x = sign j * chi b x ∧
      sign i * chi a x = sign k * chi c x := by
  by_contra bad
  have eq (x : Cube Site) :
      sign i * sign j * (chi a x * chi b x) + sign i * sign k * (chi a x * chi c x) +
      sign j * sign k * (chi b x * chi c x) = -1 := by
    have hn : ¬ (sign i * chi a x = sign j * chi b x ∧ sign i * chi a x = sign k * chi c x) :=
      fun e => bad ⟨x,e⟩
    rw [show sign i * sign j * (chi a x * chi b x) = (sign i * chi a x)*(sign j * chi b x) by ring,
      show sign i * sign k * (chi a x * chi c x) = (sign i * chi a x)*(sign k * chi c x) by ring,
      show sign j * sign k * (chi b x * chi c x) = (sign j * chi b x)*(sign k * chi c x) by ring]
    rcases unit i a x with h | h <;> rcases unit j b x with l | l <;>
      rcases unit k c x with t | t <;> norm_num [h,l,t] at hn ⊢
  have zero (d e : Finset Site) (ne : d ≠ e) (w : ℝ) :
      mean (fun x => w * (chi d x * chi e x)) = 0 := by
    have h := orthogonal d e
    rw [if_neg ne] at h
    unfold mean at h ⊢
    simp_rw [← mul_sum] at h ⊢
    rw [mul_left_comm, h, mul_zero]
  have one : mean (fun _ : Cube Site => (-1 : ℝ)) = -1 := by
    have h : (Fintype.card (Cube Site) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [mean,nsmul_eq_mul,h]
  have h := zero a b ab (sign i * sign j)
  have g := zero a c ac (sign i * sign k)
  have t := zero b c bc (sign j * sign k)
  rw [← funext eq] at one
  unfold mean at one h g t
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, mul_add, mul_add] at one
  rw [← mul_sum] at h g t
  linarith only [one,h,g,t]


/-- Arbitrary nonnegative copy magnitudes and nine independent edge signs.
A negative copy amplitude is absorbed by reversing its three signs. -/
structure Blend where
  n : Net
  r : Polarity
  s : Polarity
  t : Polarity
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c

namespace Blend
variable (d : Blend)
def mix (m : Mask) :=
  d.a * coeff d.n.x d.r m + d.b * coeff d.n.y d.s m + d.c * coeff d.n.z d.t m

def value := poly d.mix
def peak := univ.sup' ⟨((0,false) : Bit), mem_univ _⟩ (influence d.value)

theorem expansion (x : Cube Bit) :
    d.value x = d.a * poly (coeff d.n.x d.r) x + d.b * poly (coeff d.n.y d.s) x +
      d.c * poly (coeff d.n.z d.t) x := by
  simp only [value, poly, synth, mix, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem budget (h : Ready d.n) (box : ∀ x, |d.value x| ≤ 1) : d.a + d.b + d.c ≤ 1 := by
  obtain ⟨p,y,i,j,k,hx,hy,hz,ab,ac,bc⟩ := h
  obtain ⟨x,e,g⟩ := align _ _ _ ab ac bc (d.r i) (d.s j) (d.t k)
  have t := box (lift y x)
  rw [expansion, evaluates _ p.1 _ _ _ i hx, evaluates _ p.2.1 _ _ _ j hy,
    evaluates _ p.2.2 _ _ _ k hz, ← e, ← g, ← add_mul, ← add_mul, abs_mul] at t
  rcases unit (d.r i) (edge d.n.x i) x with eq | eq <;>
    rw [eq] at t <;> norm_num at t <;> exact (le_abs_self _).trans t

private lemma convex (budget : d.a+d.b+d.c ≤ 1) (x y z : ℝ) :
    (d.a*x + d.b*y + d.c*z)^2 ≤ d.a*x^2 + d.b*y^2 + d.c*z^2 := by
  let v := d.a*x + d.b*y + d.c*z
  have h := mul_nonneg (sub_nonneg.mpr budget) (sq_nonneg v)
  have ha := mul_nonneg d.ha (sq_nonneg (x-v))
  have hb := mul_nonneg d.hb (sq_nonneg (y-v))
  have hc := mul_nonneg d.hc (sq_nonneg (z-v))
  unfold v at h ha hb hc
  linarith only [h, ha, hb, hc]

private lemma bounds (p : Legal d.n) (h : d.a+d.b+d.c ≤ 1) :
    (∑ m, d.mix m ^ 2) ≤ 3/4 ∧ (∑ m, if away m then d.mix m ^ 2 else 0) ≤ 1/4 := by
  have t (m : Mask) := d.convex h (coeff d.n.x d.r m) (coeff d.n.y d.s m) (coeff d.n.z d.t m)
  constructor
  · apply (sum_le_sum (s := univ) (fun m _ => t m)).trans
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      norm _ p.1, norm _ p.2.1, norm _ p.2.2]
    linarith
  · have u (m : Mask) : (if away m then d.mix m ^ 2 else 0) ≤
        d.a * (if away m then coeff d.n.x d.r m ^ 2 else 0) +
        d.b * (if away m then coeff d.n.y d.s m ^ 2 else 0) +
        d.c * (if away m then coeff d.n.z d.t m ^ 2 else 0) := by
      by_cases e : away m
      · simp only [if_pos e]; exact t m
      · simp [e]
    apply (sum_le_sum (s := univ) (fun m _ => u m)).trans
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      private_norm _ p.1, private_norm _ p.2.1, private_norm _ p.2.2]
    linarith

private lemma degree (p : Legal d.n) (m : Mask) (hm : m.card ≠ 2) : d.mix m = 0 := by
  have zero (f : Face) (q : Proper f) (r : Polarity) : coeff f r m = 0 := by
    apply supported
    intro h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hm (info f q t).1
  simp [mix, zero _ p.1, zero _ p.2.1, zero _ p.2.2]


private lemma load (i : Bit) :
    influence d.value i = ∑ m, if i ∈ m then d.mix m ^ 2 else 0 := by
  exact influence_synth (mask := id) d.mix Function.injective_id i

private lemma total (p : Legal d.n) :
    2 * (∑ m, d.mix m ^ 2) ≤ 10 * d.peak := by
  have h : ∑ i, influence d.value i ≤ ∑ _ : Bit, d.peak :=
    sum_le_sum fun i _ => le_sup' _ (mem_univ i)
  simp only [load, sum_const, card_univ, Bit, Site, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at h
  rw [sum_comm] at h
  have e (m : Mask) : (∑ i : Bit, if i ∈ m then d.mix m ^ 2 else 0) = 2 * d.mix m ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have eq : univ.filter (fun i => i ∈ m) = m := by ext; simp
    rw [eq]
    by_cases hm : m.card = 2
    · norm_num [hm]
    · simp [d.degree p m hm]
  simp_rw [e, ← mul_sum] at h
  norm_num at h
  exact h

private lemma hub : (∑ m, d.mix m ^ 2) ≤
    (∑ m, if away m then d.mix m ^ 2 else 0) + 2 * d.peak := by
  have h (i : Bit) : influence d.value i ≤ d.peak := le_sup' _ (mem_univ i)
  have t := add_le_add (h (0,false)) (h (0,true))
  rw [load, load, ← two_mul] at t
  apply le_trans _ (add_le_add (le_refl _) t)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  by_cases e : ((0,false) : Bit) ∈ m <;> by_cases g : ((0,true) : Bit) ∈ m <;>
    simp [away,e,g,sq_nonneg]

/-- For small variance the ten-bit average suffices. Above 3/8 the
two hub bits must carry the energy left after deleting the private edges. -/
theorem floor (h : Ready d.n) (box : ∀ x, |d.value x| ≤ 1)
    (hv : 0 < variance d.value) :
    16/9 ≤ 4*d.peak / (variance d.value)^2 ∧
    (4*d.peak / (variance d.value)^2 = 16/9 → variance d.value = 3/4) := by
  have bd := d.bounds h.1 (d.budget h box)
  have ev : variance d.value ≤ ∑ m, d.mix m ^ 2 := by
    unfold variance
    exact (sub_le_self _ (sq_nonneg _)).trans
      (Walsh.energy (mask := id) d.mix Function.injective_id).le
  have hi := ev.trans bd.1
  have av : variance d.value ≤ 5*d.peak := by linarith only [ev, d.total h.1]
  have hc : variance d.value ≤ 1/4 + 2*d.peak := by
    linarith only [ev, d.hub, bd.2]
  have pos := pow_pos hv 2
  rcases hi.eq_or_lt with he | he
  · refine ⟨(le_div_iff₀ pos).mpr ?_, fun _ => he⟩
    rw [he] at hc ⊢
    linarith
  have lt : 16/9 < 4*d.peak / (variance d.value)^2 := by
    apply (lt_div_iff₀ pos).mpr
    by_cases low : variance d.value ≤ 3/8
    · linarith only [av, hv, mul_nonneg hv.le (sub_nonneg.mpr low)]
    · linarith only [hc, mul_pos (sub_pos.mpr (lt_of_not_ge low)) (sub_pos.mpr he)]
  exact ⟨lt.le,fun eq => False.elim (lt.ne eq.symm)⟩


private lemma private_edge (f : Face) (p : Proper f) (r : Polarity) (m : Mask)
    (hm : away m) (nz : coeff f r m ≠ 0) : m.image Prod.fst = edge f 0 := by
  have h : m ∈ univ.image (mask f.i f.j) := by
    by_contra bad
    exact nz (supported f r m bad)
  obtain ⟨⟨k,a,b⟩,_,rfl⟩ := mem_image.mp h
  have hk : k = 0 := (info f p (k,a,b)).2.1.mp hm
  subst k
  simp [mask, edge]

private lemma distinguish (f g : Face) (p : Proper f) (q : Proper g) (r s : Polarity)
    (ne : edge f 0 ≠ edge g 0) : ∃ m, coeff f r m ≠ coeff g s m := by
  have h := private_norm f p r
  obtain ⟨m,_,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ m, if away m then coeff f r m ^ 2 else 0) ≠ 0 by rw [h]; norm_num)
  have hm : away m := by by_contra h'; simp [h'] at e
  have nz : coeff f r m ≠ 0 := fun hz => by simp [hz] at e
  refine ⟨m,fun eq => ne ?_⟩
  exact (private_edge f p r m hm nz).symm.trans
    (private_edge g q s m hm (eq ▸ nz))

/-- If equality holds then every active face has the same coefficient
vector. Distinct private edges rule this out for two positive weights. -/
theorem strict (h : Ready d.n) (box : ∀ x, |d.value x| ≤ 1)
    (hv : 0 < variance d.value)
    (two : (0 < d.a ∧ 0 < d.b ∧ edge d.n.x 0 ≠ edge d.n.y 0) ∨
           (0 < d.a ∧ 0 < d.c ∧ edge d.n.x 0 ≠ edge d.n.z 0) ∨
           (0 < d.b ∧ 0 < d.c ∧ edge d.n.y 0 ≠ edge d.n.z 0)) :
    16/9 < 4*d.peak / (variance d.value)^2 := by
  obtain ⟨le,he⟩ := d.floor h box hv
  apply lt_of_le_of_ne le
  intro eq
  have ev : variance d.value ≤ ∑ m, d.mix m ^ 2 := by
    unfold variance
    exact (sub_le_self _ (sq_nonneg _)).trans
      (Walsh.energy (mask := id) d.mix Function.injective_id).le
  rw [he eq.symm] at ev
  have hb := d.budget h box
  let X := coeff d.n.x d.r
  let Y := coeff d.n.y d.s
  let Z := coeff d.n.z d.t
  let loss := fun m => d.a * X m ^ 2 + d.b * Y m ^ 2 + d.c * Z m ^ 2 - d.mix m ^ 2
  have nn (m : Mask) : 0 ≤ loss m := sub_nonneg.mpr (d.convex hb _ _ _)
  have zero : ∑ m, loss m ≤ 0 := by
    unfold loss X Y Z
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      norm _ h.1.1, norm _ h.1.2.1, norm _ h.1.2.2]
    linarith only [hb,ev]
  have same (m : Mask) :
      (0 < d.a → X m = d.mix m) ∧ (0 < d.b → Y m = d.mix m) ∧ (0 < d.c → Z m = d.mix m) := by
    have u := (single_le_sum (f := loss) (fun k _ => nn k) (mem_univ m)).trans zero
    have ha := mul_nonneg d.ha (sq_nonneg (X m - d.mix m))
    have hc := mul_nonneg d.hb (sq_nonneg (Y m - d.mix m))
    have hd := mul_nonneg d.hc (sq_nonneg (Z m - d.mix m))
    have hf := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (d.mix m))
    have iden : d.a * (X m - d.mix m)^2 + d.b * (Y m - d.mix m)^2 +
        d.c * (Z m - d.mix m)^2 + (1-(d.a+d.b+d.c))*(d.mix m)^2 = loss m := by
      unfold loss X Y Z mix
      ring
    refine ⟨?_,?_,?_⟩ <;> intro hp <;> by_contra ne <;>
      linarith only [u,iden,ha,hc,hd,hf,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  rcases two with ⟨a,b,e⟩ | ⟨a,c,e⟩ | ⟨b,c,e⟩
  · obtain ⟨m,ne⟩ := distinguish _ _ h.1.1 h.1.2.1 d.r d.s e
    exact ne (((same m).1 a).trans ((same m).2.1 b).symm)
  · obtain ⟨m,ne⟩ := distinguish _ _ h.1.1 h.1.2.2 d.r d.t e
    exact ne (((same m).1 a).trans ((same m).2.2 c).symm)
  · obtain ⟨m,ne⟩ := distinguish _ _ h.1.2.1 h.1.2.2 d.s d.t e
    exact ne (((same m).2.1 b).trans ((same m).2.2 c).symm)

private lemma gate_bound (f : Face) (p : Proper f) (r : Polarity) (x : Cube Bit) :
    |poly (coeff f r) x| ≤ 1 := by
  let y := fun i => x (i,false)
  let s := fun i => xor (x (i,false)) (x (i,true))
  have eq : x = lift s y := by
    funext ⟨i,b⟩
    cases b
    · rfl
    · simp [lift,s,y]
  rw [eq]
  by_cases h : ∃ k, active f s k
  · obtain ⟨k,hk⟩ := h
    rw [evaluates f p r s y k hk]
    rcases unit (r k) (edge f k) y with e | e <;> rw [e] <;> norm_num
  · rw [inactive f p r s y h]; norm_num

theorem bounded_iff (h : Ready d.n) :
    (∀ x, |d.value x| ≤ 1) ↔ d.a + d.b + d.c ≤ 1 := by
  refine ⟨d.budget h, ?_⟩
  intro cap x
  have hmul (f : Face) (p : Proper f) (r : Polarity) (w : ℝ) (hw : 0 ≤ w) :
      |w * poly (coeff f r) x| ≤ w := by
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (gate_bound f p r x)
  rw [expansion]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hmul _ h.1.1 d.r _ d.ha) (hmul _ h.1.2.1 d.s _ d.hb)))
    (hmul _ h.1.2.2 d.t _ d.hc)).trans cap)

end Blend
end
end OpenRecursion.Math.SharedTriangles
