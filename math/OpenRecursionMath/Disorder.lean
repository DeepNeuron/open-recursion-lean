import OpenRecursionMath.Interference
import OpenRecursionMath.Walsh

/-! Concentrated pair interactions. The moment identities and load data
are inputs. All inequalities below allow arbitrary signs and centering. -/
namespace OpenRecursion.Math.Disorder
open Finset Walsh Coherence
noncomputable section

variable {ι E : Type} [Fintype ι] [Fintype E]

/-- Any nonnegative reweighting gives a lower bound on squared half-width.
With q = g^4 this uses moments through order six. No graph hypotheses. -/
theorem weighted_range (g q : ι → ℝ) (c r : ℝ) (nonneg : ∀ x, 0 ≤ q x)
    (box : ∀ x, (g x + c)^2 ≤ r) :
    (∑ x, q x) * (∑ x, q x * g x ^ 2) - (∑ x, q x * g x)^2 ≤ r * (∑ x, q x)^2 := by
  have aux : (∑ x, q x * g x ^ 2) + 2*c*(∑ x, q x * g x) +
      c^2 * (∑ x, q x) ≤ r * (∑ x, q x) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (box x) (nonneg x)]
  have h : 0 ≤ ∑ x, q x := sum_nonneg fun x _ => nonneg x
  linarith only [mul_le_mul_of_nonneg_left aux h, sq_nonneg ((∑ x, q x*g x) + c*∑ x, q x)]

/-- Test the box against the square of the unshifted signal, with variance one.
The third and fourth moment identities are supplied by the graph calculation. -/
theorem moment [DecidableEq ι] (g : Cube ι → ℝ) (w h : E → ℝ) (c r p l : ℝ)
    (unit : ∑ e, w e ^ 2 = 1)
    (second : mean (fun x => g x ^ 2) = 1)
    (third : mean (fun x => g x ^ 3) = 2 * ∑ e, w e * h e)
    (fourth : mean (fun x => g x ^ 4) = 3 - 3*p + 4*l + 6 * ∑ e, h e ^ 2)
    (box : ∀ x, (g x + c)^2 ≤ r) :
    3 - 3*p + 4*l + 2 * ∑ e, h e ^ 2 ≤ r := by
  have cs := sum_mul_sq_le_sq_mul_sq univ w h
  rw [unit, one_mul] at cs
  have aux : mean (fun x => g x ^ 4) + 2*c * mean (fun x => g x ^ 3) +
      c^2 * mean (fun x => g x ^ 2) ≤ r * mean (fun x => g x ^ 2) := by
    unfold mean
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hx := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (box x) (sq_nonneg (g x)))
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (Cube ι))))
    linarith only [hx]
  rw [second, third, fourth] at aux
  linarith only [aux, cs, sq_nonneg (c + 2 * ∑ e, w e * h e)]

/-- The normalized peak load is too high for a win, even ignoring edge
concentration. V is the box-normalized variance, z the row RMS. -/
theorem peak (u r V z : ℝ) (inv : r * V = 1) (energy : u * V = z^2)
    (hv : 0 < V) (cap : V ≤ 1) (hz : 0 ≤ z)
    (row : V ≤ 1 - 24/17*z + 2*z^2) (high : 10/27 ≤ u) :
    16/9 < 4*u*r := by
  by_contra! win
  have hu : u ≤ 4/9*V := by
    linarith only [mul_le_mul_of_nonneg_right win hv.le,
      congrArg (fun a : ℝ => u*a) inv]
  have hvz : 3/2*z ≤ V := by
    by_contra! lt
    linarith only [energy, mul_le_mul_of_nonneg_right hu hv.le,
      mul_pos (sub_pos.mpr lt) (show 0 < 3/2*z + V by linarith)]
  have lz : 5/9 ≤ z := by
    by_contra! lt
    have zp : 0 < z := by
      rcases hz.eq_or_lt with h|h
      · rw [← h] at energy
        linarith [mul_pos (show 0 < u by linarith) hv]
      exact h
    linarith only [energy, mul_le_mul_of_nonneg_right high hv.le, hvz,
      mul_pos (sub_pos.mpr lt) zp]
  have uz : z ≤ 2/3 := by linarith
  linarith only [row, hvz, lz, uz, mul_nonneg (sub_nonneg.mpr lz) (sub_nonneg.mpr uz)]

/-- Sharp load envelope above 1/3. Count entries larger than the remainder
t instead of sorting vertices. -/
theorem envelope (d : ι → ℝ) (u : ℝ) (total : ∑ i, d i = 2)
    (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ u)
    (lo : 1/3 ≤ u) (hi : u ≤ 10/27) :
    ∑ i, d i ^ 2 ≤ 5*u^2 + (2-5*u)^2 := by
  classical
  let t := 2-5*u
  let s := univ.filter fun i => t < d i
  have ht : 0 ≤ t := by unfold t; linarith
  have hu : t ≤ u := by unfold t; linarith
  have pos : 0 ≤ u := ht.trans hu
  by_cases few : s.card ≤ 5
  · have h : ∑ i, d i^2 ≤ ∑ i, (t*d i + if t < d i then u*(u-t) else 0) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨a,b⟩ := bounds i
      split
      · linarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ u+d i-t by linarith)]
      · nlinarith
    rw [sum_add_distrib, ← mul_sum, total, ← sum_filter, sum_const, nsmul_eq_mul] at h
    have hc : (s.card : ℝ) ≤ 5 := by exact_mod_cast few
    have k := mul_le_mul_of_nonneg_right hc (mul_nonneg pos (sub_nonneg.mpr hu))
    unfold s t at *
    linarith only [k,h]
  · have h : ∑ i, d i^2 ≤ ∑ i, ((u+t)*d i - if t < d i then u*t else 0) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨a,b⟩ := bounds i
      split
      · next h => linarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h.le)]
      · nlinarith
    rw [sum_sub_distrib, ← mul_sum, total, ← sum_filter, sum_const, nsmul_eq_mul] at h
    have hc : (6 : ℝ) ≤ s.card := by exact_mod_cast (show 6 ≤ s.card by omega)
    have k := mul_le_mul_of_nonneg_right hc (mul_nonneg pos ht)
    unfold s t at *
    linarith only [k,h]

section Row
variable [DecidableEq ι]

def coeff (f : Cube ι → ℝ) (s : Finset ι) : ℝ :=
  mean fun x => f x * chi s x

lemma expand (f : Cube ι → ℝ) :
    f = synth (fun s : Finset ι => chi s) (coeff f) := by
  funext x
  have kernel (y : Cube ι) : ∑ s : Finset ι, chi s y * chi s x =
      if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    have h : (univ : Finset ι).powerset = univ := by ext; simp
    unfold chi
    simp only [← prod_mul_distrib]
    rw [← h]
    have a := prod_add (fun i => sign (y i)*sign (x i)) (fun _ => (1:ℝ)) univ
    simp only [prod_const_one, mul_one] at a
    rw [← a]
    split
    · next he =>
        subst y
        have b (i : ι) : sign (x i)*sign (x i)+1 = 2 := by
          rcases sign_cases (x i) with e|e <;> rw [e] <;> norm_num
        simp [b, Cube, Fintype.card_fun]
    · next he =>
        obtain ⟨i,hi⟩ := Function.ne_iff.mp he
        apply prod_eq_zero (mem_univ i)
        cases e : y i <;> cases a' : x i <;> simp [e,a',sign] at hi ⊢
  unfold synth coeff mean
  simp only [sum_mul]
  rw [sum_comm]
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  conv_rhs =>
    arg 2; ext y
    arg 2; ext s
    rw [← mul_assoc, mul_assoc _ (chi s y)]
  simp only [← mul_sum, kernel]
  simp [mul_ite, hn, mul_comm, mul_left_comm, mul_assoc]

theorem even_gap (f : Cube ι → ℝ) (even : ∀ x, f (fun i => !(x i)) = f x) :
    2 * (mean (fun x => f x ^ 2) - mean f ^ 2) ≤ ∑ i, influence f i := by
  have sing (i : ι) : coeff f {i} = 0 := by
    let neg : Cube ι → Cube ι := fun x j => !(x j)
    have hn : Function.Involutive neg := by intro x; funext j; simp [neg]
    let g := fun x => (Fintype.card (Cube ι) : ℝ)⁻¹ * (f x * chi {i} x)
    have eq : ∑ x, g (neg x) = ∑ x, g x :=
      Equiv.sum_comp (Function.Involutive.toPerm _ hn) g
    have opp (x) : g (neg x) = -g x := by
      have e : sign (!(x i)) = -sign (x i) := by cases x i <;> simp [sign]
      simp [g,neg,even,chi,e]
    simp only [opp,sum_neg_distrib] at eq
    change ∑ x, g x = 0
    linarith
  have zero : coeff f ∅ = mean f := by simp [coeff,chi]
  have inj : Function.Injective (fun s : Finset ι => s) := Function.injective_id
  have en := energy (coeff f) inj
  have inf := influence_synth (coeff f) inj
  rw [← expand f] at en inf
  rw [en, ← zero]
  simp_rw [inf]
  rw [sum_comm, ← show (∑ s : Finset ι, if s = ∅ then coeff f s ^ 2 else 0)
      = coeff f ∅ ^ 2 by simp, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← sum_filter, h, sum_const, nsmul_eq_mul]
  by_cases e : s = ∅
  · simp [e]
  rw [if_neg e, sub_zero]
  by_cases he : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he
    simp [sing]
  have h0 := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ s.card by omega)) (sq_nonneg _)

/-- A linear row is odd and has total influence equal to its energy.
Evenness of its absolute value gives the sharp squared L1 estimate. -/
theorem absolute_row (a : Cube ι → ℝ) (odd : ∀ x, a (fun i => !(x i)) = -a x)
    (linear : ∑ i, influence a i = mean (fun x => a x ^ 2)) :
    mean (fun x => a x ^ 2) ≤ 2 * mean (fun x => |a x|) ^ 2 := by
  have h := even_gap (fun x => |a x|) (by intro x; simp [odd])
  simp only [sq_abs] at h
  have k : ∑ i, influence (fun x => |a x|) i ≤ ∑ i, influence a i := by
    refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have l := abs_abs_sub_abs_le (a x) (a (flip i x))
    have v := mul_self_le_mul_self (abs_nonneg _) l
    rw [← sq, ← sq, sq_abs, sq_abs] at v
    linarith only [v]
  linarith only [h,k,linear]

theorem row_bound (a b : Cube ι → ℝ) (V z : ℝ)
    (odd : ∀ x, a (fun i => !(x i)) = -a x)
    (linear : ∑ i, influence a i = mean (fun x => a x ^ 2))
    (energy : mean (fun x => a x ^ 2) = z^2)
    (rest : V - z^2 ≤ mean (fun x => b x ^ 2))
    (box : ∀ x, |b x| + |a x| ≤ 1) :
    V ≤ 1 - 24/17*z + 2*z^2 := by
  have k := absolute_row a odd linear
  have nn : 0 ≤ mean (fun x => |a x|) := by
    exact sum_nonneg fun x _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (abs_nonneg _)
  have l : 12/17*z ≤ mean (fun x => |a x|) := by
    by_contra! lt
    linarith only [energy,k,sq_nonneg z,mul_pos (sub_pos.mpr lt)
      (show 0 < 12/17*z + mean (fun x => |a x|) by linarith)]
  have one : mean (fun _ : Cube ι => (1:ℝ)) = 1 := by
    have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [mean,hn]
  have h : mean (fun x => b x ^ 2) ≤ mean (fun _ : Cube ι => (1:ℝ)) -
      2 * mean (fun x => |a x|) + mean (fun x => a x ^ 2) := by
    unfold mean
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have m := mul_self_le_mul_self (abs_nonneg (b x)) (show |b x| ≤ 1-|a x| by linarith [box x])
    rw [← sq,sq_abs,← sq,sub_sq,sq_abs] at m
    linarith only [mul_le_mul_of_nonneg_left m
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (Cube ι))))]
  linarith only [one,h,rest,energy,l]
end Row

/-- The moment lower bound and the row bound overlap. The only possible
ties are the two uniform-load endpoints, on six or nine active signs. -/
theorem concentration (d : ι → ℝ) (u r : ℝ) (total : ∑ i, d i = 2)
    (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ u)
    (floor : 2/9 ≤ u)
    (lower : 10/3 - 3 * ∑ i, d i ^ 2 ≤ r)
    (busy : 10/27 ≤ u → 16/9 < 4*u*r) :
    16/9 ≤ 4*u*r ∧ (4*u*r = 16/9 →
      (u = 2/9 ∨ u = 1/3) ∧ ∀ i, d i = 0 ∨ d i = u) := by
  have pos : 0 < u := by linarith
  by_cases high : 10/27 ≤ u
  · exact ⟨(busy high).le, fun h => ((busy high).ne h.symm).elim⟩
  by_cases mid : 1/3 < u
  · have e := envelope d u total bounds mid.le (le_of_not_ge high)
    have q : 0 < -90*u^2 + 30*u + 4/3 := by
      linarith [mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr (le_of_not_ge high))]
    have gt : 16/9 < 4*u*r := by
      linarith only [mul_pos (sub_pos.mpr mid) q,
        mul_le_mul_of_nonneg_left lower pos.le, mul_le_mul_of_nonneg_left e pos.le]
    exact ⟨gt.le, fun h => (gt.ne h.symm).elim⟩
  have h (i) (_ : i ∈ (univ : Finset ι)) : d i ^ 2 ≤ u*d i := by
    nlinarith [(bounds i).1,(bounds i).2]
  have e := sum_le_sum h
  rw [← mul_sum,total] at e
  have k : 6*(u-2/9)*(1/3-u) ≤ u*r-4/9 := by
    linarith only [mul_le_mul_of_nonneg_left lower pos.le, mul_le_mul_of_nonneg_left e pos.le]
  have a := sub_nonneg.mpr floor
  have b := sub_nonneg.mpr (le_of_not_gt mid)
  refine ⟨by linarith [mul_nonneg a b], fun tie => ⟨?_,fun i => ?_⟩⟩
  · by_contra! bad
    linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne floor bad.1.symm))
      (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt mid) bad.2))]
  · by_contra! bad
    have lt : d i ^ 2 < u*d i := by
      linarith [mul_pos (lt_of_le_of_ne (bounds i).1 bad.1.symm)
        (sub_pos.mpr (lt_of_le_of_ne (bounds i).2 bad.2))]
    have strict := sum_lt_sum h ⟨i,mem_univ i,lt⟩
    rw [← mul_sum,total] at strict
    linarith only [tie,mul_nonneg a b,mul_le_mul_of_nonneg_left lower pos.le,
      mul_lt_mul_of_pos_left strict pos]


/-- Combine the normalized graph identities with the two box tests.
The concentration condition includes K ≤ 12 and can also use two-step energy.
No transitivity, sign rule or minimum edge weight is required. -/
theorem obstruction [DecidableEq ι] (d : ι → ℝ) (w h : E → ℝ)
    (g a b : Cube ι → ℝ) (u r c V z : ℝ)
    (size : Fintype.card ι ≤ 9)
    (total : ∑ i, d i = 2) (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ u)
    (unit : ∑ e, w e ^ 2 = 1)
    (second : mean (fun x => g x ^ 2) = 1)
    (third : mean (fun x => g x ^ 3) = 2 * ∑ e, w e * h e)
    (fourth : mean (fun x => g x ^ 4) =
      3 - 3 * ∑ i, d i ^ 2 + 4 * ∑ e, w e ^ 4 + 6 * ∑ e, h e ^ 2)
    (box : ∀ x, (g x + c)^2 ≤ r)
    (inv : r * V = 1) (energy : u * V = z^2)
    (hv : 0 < V) (cap : V ≤ 1) (hz : 0 ≤ z)
    (odd : ∀ x, a (fun i => !(x i)) = -a x)
    (linear : ∑ i, influence a i = mean (fun x => a x ^ 2))
    (rowEnergy : mean (fun x => a x ^ 2) = z^2)
    (rest : V - z^2 ≤ mean (fun x => b x ^ 2))
    (rowBox : ∀ x, |b x| + |a x| ≤ 1)
    (concentrated : 1/12 ≤ (∑ e, w e ^ 4) + (∑ e, h e ^ 2)/2) :
    16/9 ≤ 4*u*r ∧ (4*u*r = 16/9 → (∀ i, 0 < d i) →
      Fintype.card ι = 6 ∨ Fintype.card ι = 9) := by
  have m := moment g w h c r (∑ i, d i ^ 2) (∑ e, w e ^ 4) unit second third fourth box
  have row := row_bound a b V z odd linear rowEnergy rest rowBox
  have peakBound := peak u r V z inv energy hv cap hz row
  have aux := sum_le_sum (s := univ) (fun i _ => (bounds i).2)
  rw [total,sum_const,card_univ,nsmul_eq_mul] at aux
  have floor : 2/9 ≤ u := by
    have h9 : (Fintype.card ι : ℝ) ≤ 9 := by exact_mod_cast size
    have hu : 0 ≤ u := by
      by_contra! neg
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) neg.le]
    linarith [mul_le_mul_of_nonneg_right h9 hu]
  obtain ⟨bound,eq⟩ := concentration d u r total bounds floor
    (by linarith only [m,concentrated]) peakBound
  refine ⟨bound, fun tie active => ?_⟩
  obtain ⟨casesU,uniform⟩ := eq tie
  have hd : ∀ i, d i = u := fun i => (uniform i).resolve_left (active i).ne'
  simp only [hd,sum_const,card_univ,nsmul_eq_mul] at total
  rcases casesU with e|e
  · right
    rw [e] at total
    exact_mod_cast (show (Fintype.card ι : ℝ) = 9 by linarith)
  · left
    rw [e] at total
    exact_mod_cast (show (Fintype.card ι : ℝ) = 6 by linarith)

/-! Direct integer check of the closest retained eight-site candidate.
Masks use little-endian bits. Global spin reversal allows fixing bit 7. -/
namespace Eight

def bonds : List (Nat × Nat × Int) := [
  (0,1,4956), (0,2,30), (0,3,4970), (0,4,-4973), (0,5,-3), (0,6,-4946), (0,7,-9955),
  (1,2,-5002), (1,3,-10000), (1,4,41), (1,5,-5021), (1,6,5), (1,7,-4943),
  (2,3,4983), (2,4,4982), (2,5,-9966), (2,6,-4985), (2,7,-18),
  (3,4,-24), (3,5,4989), (3,6,23), (3,7,-4969),
  (4,5,-4961), (4,6,9929), (4,7,-4958),
  (5,6,5003), (5,7,-11), (6,7,-4958)]

def value (x : Nat) : Int :=
  bonds.foldl (fun acc e =>
    if x.testBit e.1 == x.testBit e.2.1 then acc + e.2.2 else acc - e.2.2) 0

def mass : Int := bonds.foldl (fun acc e => acc + e.2.2^2) 0

def load (i : Nat) : Int :=
  bonds.foldl (fun acc e =>
    if i == e.1 || i == e.2.1 then acc + e.2.2^2 else acc) 0

set_option maxHeartbeats 1500000 in
theorem endpoints :
    value 46 = -39974 ∧ value 105 = 40058 ∧
    mass = 793019540 ∧ load 1 = 199227336 ∧
    16 * mass^2 < 9 * load 1 * (value 105 - value 46)^2 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem ranges :
    ((List.range 8).all fun i => decide (load i ≤ 199227336)) = true ∧
    ((List.range 128).all fun x => decide (-39974 ≤ value x ∧ value x ≤ 40058)) = true := by
  decide +kernel

end Eight
end
end OpenRecursion.Math.Disorder
