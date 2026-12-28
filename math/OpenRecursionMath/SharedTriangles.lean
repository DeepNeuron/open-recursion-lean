import OpenRecursionMath.Interference
import Mathlib.Data.Fintype.Powerset

/-! Three signed triangle gates around one site. The selectors and first
signs at each site are independent Boolean coordinates. Only small
selector and mask tables use kernel reduction. -/
namespace OpenRecursion.Math.SharedTriangles
open Finset Walsh Coherence
noncomputable section

abbrev Site := Fin 5
abbrev Bit := Site × Bool
abbrev Mask := Finset Bit

structure Face where
  i : Site
  j : Site
  h : Bool
  u : Bool
  v : Bool
  deriving DecidableEq

def Proper (f : Face) : Prop := f.i ≠ 0 ∧ f.j ≠ 0 ∧ f.i ≠ f.j

-- The private edge requests (u,v). On each of the two spokes the
-- outer request is reversed. The hub uses opposite channels.
def ends (i j : Site) : Fin 3 → Site × Site
  | 0 => (i,j)
  | 1 => (0,i)
  | 2 => (0,j)

def request (f : Face) : Fin 3 → Bool × Bool
  | 0 => (f.u,f.v)
  | 1 => (f.h,!f.u)
  | 2 => (!f.h,!f.v)

abbrev Term := Fin 3 × Bool × Bool

def mask (i j : Site) (t : Term) : Mask :=
  let e := ends i j t.1
  {(e.1,t.2.1), (e.2,t.2.2)}

def away (s : Mask) : Prop := (0,false) ∉ s ∧ (0,true) ∉ s
instance (s : Mask) : Decidable (away s) := by unfold away; infer_instance

lemma info (f : Face) (p : Proper f) (t : Term) :
    (mask f.i f.j t).card = 2 ∧ (away (mask f.i f.j t) ↔ t.1 = 0) ∧
    (ends f.i f.j t.1).1 ≠ (ends f.i f.j t.1).2 := by
  have tab : ∀ i j : Site, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ t : Term,
      (mask i j t).card = 2 ∧ (away (mask i j t) ↔ t.1 = 0) ∧
      (ends i j t.1).1 ≠ (ends i j t.1).2 := by decide
  exact tab _ _ p.1 p.2.1 p.2.2 t

set_option maxHeartbeats 2000000 in
private lemma inj (f : Face) (p : Proper f) : Function.Injective (mask f.i f.j) := by
  have tab : ∀ i j : Site, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ a b : Term,
      mask i j a = mask i j b → a = b := by decide
  exact fun a b => tab _ _ p.1 p.2.1 p.2.2 a b

abbrev Polarity := Fin 3 → Bool
def phase (u a : Bool) : ℝ := if a then sign u else 1
def weight (f : Face) (r : Polarity) (t : Term) : ℝ :=
  let k := t.1
  sign (r k) * phase (request f k).1 t.2.1 * phase (request f k).2 t.2.2 / 4

def coeff (f : Face) (r : Polarity) (s : Mask) : ℝ :=
  ∑ t, if mask f.i f.j t = s then weight f r t else 0

private lemma at_mask (f : Face) (p : Proper f) (r : Polarity) (t : Term) :
    coeff f r (mask f.i f.j t) = weight f r t := by
  unfold coeff
  simp only [(inj f p).eq_iff, sum_ite_eq', mem_univ, if_true]

private lemma square (f : Face) (r : Polarity) (t : Term) : weight f r t ^ 2 = 1/16 := by
  have h (x y : Bool) : phase x y ^ 2 = 1 := by cases x <;> cases y <;> norm_num [phase, sign]
  unfold weight
  simp only [div_pow, mul_pow, h]
  rcases sign_cases (r t.1) with e | e <;> rw [e] <;> norm_num

lemma supported (f : Face) (r : Polarity) (s : Mask)
    (hs : s ∉ univ.image (mask f.i f.j)) : coeff f r s = 0 := by
  exact sum_eq_zero fun t ht => if_neg fun e => hs (mem_image.mpr ⟨t,ht,e⟩)

private lemma integrate (f : Face) (p : Proper f) (r : Polarity) (g : Mask → ℝ → ℝ)
    (z : ∀ s, g s 0 = 0) :
    ∑ s, g s (coeff f r s) = ∑ t, g (mask f.i f.j t) (weight f r t) := by
  rw [← sum_subset (subset_univ (univ.image (mask f.i f.j)))
    (fun s _ hs => show g s (coeff f r s) = 0 by rw [supported f r s hs, z])]
  rw [sum_image (inj f p).injOn]
  simp_rw [at_mask f p]

lemma norm (f : Face) (p : Proper f) (r : Polarity) :
    ∑ s, coeff f r s ^ 2 = 3/4 := by
  rw [integrate f p r (fun _ v => v^2) (by simp)]
  simp [square, Term, Fintype.card_prod, nsmul_eq_mul]
  norm_num

lemma private_norm (f : Face) (p : Proper f) (r : Polarity) :
    ∑ s, (if away s then coeff f r s ^ 2 else 0) = 1/4 := by
  rw [integrate f p r (fun s v => if away s then v^2 else 0) (by simp)]
  have h (t : Term) := (info f p t).2.1
  simp only [h, square, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (univ.filter (fun t : Term => t.1 = 0)).card = 4 by decide]
  norm_num


def poly (c : Mask → ℝ) := synth (fun s => chi s) c

def lift (s x : Cube Site) : Cube Bit := fun (i,b) =>
  if b then xor (x i) (s i) else x i

def active (f : Face) (s : Cube Site) (k : Fin 3) : Prop :=
  (s (ends f.i f.j k).1, s (ends f.i f.j k).2) = request f k
instance (f : Face) (s : Cube Site) (k : Fin 3) : Decidable (active f s k) := by
  unfold active
  infer_instance

def edge (f : Face) (k : Fin 3) : Finset Site :=
  {(ends f.i f.j k).1, (ends f.i f.j k).2}

private lemma exclusive (f : Face) (s : Cube Site) {k l : Fin 3}
    (a : active f s k) (b : active f s l) : l = k := by
  fin_cases k <;> fin_cases l <;> simp [active, ends, request] at a b ⊢ <;>
    simp_all

private lemma half (s x : Cube Site) (i : Site) (u : Bool) :
    (∑ b, phase u b * sign (lift s x (i,b))) =
      if s i = u then 2 * sign (x i) else 0 := by
  simp [Fintype.sum_bool, lift, phase]
  cases s i <;> cases u <;> cases x i <;> norm_num [sign]

private lemma slot (f : Face) (p : Proper f) (r : Polarity) (s x : Cube Site) (k : Fin 3) :
    (∑ a, ∑ b, weight f r (k,a,b) * chi (mask f.i f.j (k,a,b)) (lift s x)) =
      if active f s k then sign (r k) * chi (edge f k) x else 0 := by
  let i := (ends f.i f.j k).1
  let j := (ends f.i f.j k).2
  have ne : i ≠ j := (info f p (k,false,false)).2.2
  have nb (a b : Bool) : (i,a) ≠ (j,b) := fun h => ne (Prod.mk.inj h).1
  let u := (request f k).1
  let v := (request f k).2
  calc
    _ = sign (r k) / 4 * (∑ a, phase u a * sign (lift s x (i,a))) *
        (∑ b, phase v b * sign (lift s x (j,b))) := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      change sign (r k) * phase u a * phase v b / 4 * chi {(i,a),(j,b)} (lift s x) = _
      rw [chi, prod_pair (nb a b)]
      ring
    _ = _ := by
      rw [half, half]
      change _ = if (s i,s j) = (u,v) then sign (r k) * chi {i,j} x else 0
      rw [chi, prod_pair ne]
      by_cases hu : s i = u <;> by_cases hv : s j = v <;> simp [hu,hv]
      ring

theorem evaluates (f : Face) (p : Proper f) (r : Polarity) (s x : Cube Site)
    (k : Fin 3) (h : active f s k) :
    poly (coeff f r) (lift s x) = sign (r k) * chi (edge f k) x := by
  rw [poly, synth, integrate f p r (fun m w => w * chi m (lift s x)) (by simp)]
  simp only [Term, Fintype.sum_prod_type, slot f p]
  rw [sum_eq_single k, if_pos h]
  · exact fun l _ hl => if_neg fun b => hl (exclusive f s h b)
  · simp

theorem inactive (f : Face) (p : Proper f) (r : Polarity) (s x : Cube Site)
    (h : ¬ ∃ k, active f s k) : poly (coeff f r) (lift s x) = 0 := by
  rw [poly, synth, integrate f p r (fun m w => w * chi m (lift s x)) (by simp)]
  simp only [Term, Fintype.sum_prod_type, slot f p]
  exact sum_eq_zero fun k _ => if_neg fun hk => h ⟨k,hk⟩

end
end OpenRecursion.Math.SharedTriangles
