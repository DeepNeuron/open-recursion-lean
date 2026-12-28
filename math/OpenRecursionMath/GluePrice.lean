import OpenRecursionMath.GlueSparse
namespace OpenRecursion.Math.Glue
open Finset
noncomputable section
def gap := 3 - 2 * √2

theorem ip_add (a x y : X) : ip a (x+y) = ip a x + ip a y := by simp [ip,mul_add,sum_add_distrib]

theorem gap_nn : 0 ≤ gap := by
  unfold gap; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem budget_known {v} (h : Known v) : Budget S (liftZ v) := by
  obtain ⟨s,h⟩ := h
  intro a ha
  have e := box_mem h a ha
  rw [point,ip_mul] at e
  norm_num [S]; linarith

variable {I : Type} [Fintype I] [DecidableEq I]

theorem combine {b : I → X} (h : ∀ y, eval b y ≤ L y)
    (i j : I) (r : I → ℝ) (hr : ∀ i, |r i| ≤ gap)
    {v w} (hv : Known v) (hw : Known w)
    (pv : 0 < liftZ v 16) (nw : liftZ w 16 < 0) :
    let p := liftZ v 16
    let q := -liftZ w 16
    q * ip (b i + r i • unit 16) (liftZ v) + p * ip (b j + r j • unit 16) (liftZ w)
      ≤ (q+p) * (3 * S) := by
  intro p q
  have np : 0 < p := pv
  have nq : 0 < q := neg_pos.mpr nw
  have hp : p = A (liftZ v) := (abs_of_pos pv).symm
  have hq : q = A (liftZ w) := (abs_of_neg nw).symm
  rw [ip_aff,ip_aff,ip_unit,ip_unit,show liftZ v 16 = p by rfl,show liftZ w 16 = -q by simp [q]]
  by_cases ne : i = j
  · subst j
    let z := q • liftZ v + p • liftZ w
    have a : Budget ((q+p)*S) z := by
      intro u hu
      unfold z; rw [ip_add,ip_mul,ip_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (budget_known hv u hu) nq.le)
        (mul_le_mul_of_nonneg_left (budget_known hw u hu) np.le)
    have e : z 16 = 0 := by
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,p,q]; ring
    have m := (alone h i z).trans (balanced_scaled (by unfold S; positivity) a e)
    unfold z at m
    rw [ip_add,ip_mul,ip_mul] at m
    linarith
  have u := apart h ne (q • liftZ v) (p • liftZ w)
  rw [ip_mul,ip_mul,scale_P nq.le,scale_P np.le] at u
  have l := u.trans ((add_le_add le_rfl (pair_ports (liftZ v) (liftZ w) nq.le np.le)).trans
    (pair_bound hv hw hp hq np nq))
  have rp := (abs_le.mp (hr i)).2
  have rq := (abs_le.mp (hr j)).1
  have d : r i * p ≤ gap * S :=
    (mul_le_mul_of_nonneg_right rp np.le).trans
      (mul_le_mul_of_nonneg_left (hp.le.trans (tilt_le hv)) gap_nn)
  have f : r j * -q ≤ gap * S := by
    rw [show r j * -q = (-r j) * q by ring]
    exact (mul_le_mul_of_nonneg_right (neg_le.mp rq) nq.le).trans
      (mul_le_mul_of_nonneg_left (hq.le.trans (tilt_le hw)) gap_nn)
  have d' := mul_le_mul_of_nonneg_left d nq.le
  have f' := mul_le_mul_of_nonneg_left f np.le
  unfold gap at d' f'
  linarith only [l,d',f']

/-- One price for the two terminal parities. Pairwise compatibility of
the lower and upper bounds suffices for any finite number of pages. -/
theorem price [Nonempty I] {b : I → X} (h : ∀ y, eval b y ≤ L y)
    (r : I → ℝ) (hr : ∀ i, |r i| ≤ gap) :
    ∃ t : ℝ, ∀ i v, Known v → ip (b i + r i • unit 16) (liftZ v) ≤ 3*S + t * liftZ v 16 := by
  classical
  let B (i) := b i + r i • unit 16
  let A := (univ ×ˢ finite_known.toFinset).filter (fun p : I × Z => 0 < liftZ p.2 16)
  have mem (i v) : (i,v) ∈ A ↔ Known v ∧ 0 < liftZ v 16 := by simp [A]
  have ne : A.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have z : 0 < seed 0 16 := by native_decide
    exact ⟨_,(mem i (seed 0)).mpr ⟨⟨0,.root⟩,by simpa [liftZ] using z⟩⟩
  let rate (a : I × Z) := (ip (B a.1) (liftZ a.2) - 3*S) / liftZ a.2 16
  obtain ⟨⟨i,v⟩,hv,m⟩ := exists_max_image A rate ne
  obtain ⟨kv,p⟩ := (mem i v).mp hv
  let t := rate (i,v)
  have e : t * liftZ v 16 = ip (B i) (liftZ v) - 3*S := div_mul_cancel₀ _ p.ne'
  refine ⟨t,fun j w hw => ?_⟩
  rcases lt_trichotomy 0 (liftZ w 16) with q|q|q
  · exact sub_le_iff_le_add'.mp ((div_le_iff₀ q).mp (m (j,w) ((mem j w).mpr ⟨hw,q⟩)))
  · have a := (alone h j (liftZ w)).trans
      (balanced_scaled (by norm_num [S]) (budget_known hw) q.symm)
    rw [ip_aff,ip_unit,← q]; linarith
  · have l := combine h i j r hr kv hw p q
    dsimp only at l
    unfold B at e
    apply le_of_mul_le_mul_left _ p
    linarith only [l,congrArg (fun z => z * liftZ w 16) e]

end
end OpenRecursion.Math.Glue
