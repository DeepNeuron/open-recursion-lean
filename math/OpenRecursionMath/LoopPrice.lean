import OpenRecursionMath.LoopFlat
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section

/-- The clipping proof works for any multiplier certified on the two
finite lists, subject to the zero-tilt ceiling. -/
structure Tariff (w : Site → Weight) (m : ℝ) : Prop where
  cheap : Cheap w
  nn : 0 ≤ m
  top : m ≤ 35/34
  full : ∀ {v}, Known v → Flat (liftZ v) ∨ m * net w (liftZ v) ≤ 3*S
  face : ∀ f {v}, Glue.Known v → Flat (orient f (liftZ (padZ v))) ∨
    m * net w (orient f (liftZ (padZ v))) ≤ 3*Glue.S

theorem planeR (f : Bool) (g b w) {m} (hw : Tariff w m) (ag : onAxis g (axis f))
    (h : ∀ x, x (axis (!f)) = 0 → side g x → ip b x ≤ m * net w x) :
    Good (fun x => x (axis (!f)) = 0 ∧ side g x) b := by
  have cl : Closed (fun x => x (axis (!f)) = 0) := by
    intro x y a c p q _ _;simp [a,c]
  apply clip cl
  · intro x r hr hx e
    have u (y) (hy : Flat y) := h y (by cases f; exact hy.2; exact hy.1)
      (le_of_eq ((ag y).mpr (by cases f; exact hy.1; exact hy.2)).symm)
    exact flat_scaled hw.cheap hw.nn hw.top u hr hx (by
      have a := (ag x).mp e.2
      cases f
      · exact ⟨a,e.1⟩
      exact ⟨e.1,a⟩)
  intro d neg pos x r hr hx he
  have z : Good Face (orient f d) := by
    apply face_transfer
    intro v hv
    let y := liftZ (padZ v)
    have e : orient f y (axis (!f)) = 0 := by
      rw [← (axes f (orient f y)).2,oriented]
      change ((padZ v 17 : ℤ) : ℝ) = 0
      rw [show padZ v 17 = 0 by rfl];simp
    have eip : ip (orient f d) y = ip d (orient f y) := by
      rw [← orient_ip f d (orient f y),oriented]
    change ip (orient f d) y ≤ _
    rw [eip]
    rcases lt_or_ge (ip g (orient f y)) 0 with t|t
    · exact neg _ _ (by norm_num [Glue.S]) (orient_budget f (face_budget hv)) e t
    apply le_trans (pos _ t)
    rcases hw.face f hv with z|z
    · have u (y) (hy : Flat y) := h y (by cases f;exact hy.2;exact hy.1)
        (le_of_eq ((ag y).mpr (by cases f;exact hy.1;exact hy.2)).symm)
      exact flat_scaled hw.cheap hw.nn hw.top u (by norm_num [Glue.S]) (orient_budget f (face_budget hv)) z
    apply le_trans (h _ e t); linarith
  rw [← orient_ip f d x]
  exact z _ _ hr (orient_budget f hx) ((axes f x).2.trans he)

theorem quadrantR (b g k w) {m} (hw : Tariff w m) (ag : onAxis g 16) (ak : onAxis k 17)
    (h : ∀ y, side g y → side k y → ip b y ≤ m * net w y) :
    Good (fun x => side g x ∧ side k x) b := by
  have cl : Closed (side g) := by
    intro x y a d p q hp hq
    rw [side,add_ip,ip_mul,ip_mul]
    exact add_nonneg (mul_nonneg hp.le a) (mul_nonneg hq.le d)
  apply clip cl
  · intro x r hr hx e
    exact planeR false g b w hw ag (fun y a d => h y d (le_of_eq ((ak y).mpr a).symm))
      x r hr hx ⟨(ak x).mp e.2,e.1⟩
  intro c nk pk
  have trivialClosed : Closed (fun _ => True) := by unfold Closed; intros;trivial
  have p : Good (fun x => True ∧ 0 ≤ ip g x) c := by
    apply clip trivialClosed
    · intro x r hr hx e
      rcases lt_or_ge (ip k x) 0 with t|t
      · exact nk x r hr hx (le_of_eq e.2.symm) t
      exact (pk x t).trans (planeR true k b w hw ak (fun y a d => h y (le_of_eq ((ag y).mpr a).symm) d)
        x r hr hx ⟨(ag x).mp e.2,t⟩)
    intro d ng pg
    apply from_interior
    intro v hv
    have r : (0 : ℝ) < S := by norm_num [S]
    rcases lt_or_ge (ip g (liftZ v)) 0 with a|a
    · exact ng _ _ r (known_budget hv) trivial a
    apply le_trans (pg _ a)
    rcases lt_or_ge (ip k (liftZ v)) 0 with t|t
    · exact nk _ _ r (known_budget hv) a t
    apply le_trans (pk _ t)
    rcases hw.full hv with z|z
    · have u (y) (hy : Flat y) := h y (le_of_eq ((ag y).mpr hy.1).symm)
        (le_of_eq ((ak y).mpr hy.2).symm)
      exact flat_scaled hw.cheap hw.nn hw.top u r (known_budget hv) z
    apply le_trans (h _ a t);linarith
  exact fun x r hr hx a => p _ _ hr hx ⟨trivial,a⟩
theorem scaled_price {w : Site → Weight} {m} (hw : Tariff w m) {x r} (hr : 0 ≤ r) (hx : Budget r x) :
    m * net w x ≤ 3*r := by
  obtain ⟨g,ag,gx,eg⟩ := direction x 16
  obtain ⟨k,ak,kx,ek⟩ := direction x 17
  choose a ae au using fan_minor x
  choose d da de dd using direction x
  let p (i : Site) : X := if i.val < 2 then g else if i.val < 4 then k else 0
  let b (i : Site) := (w i).a • a i + (w i).c • d (joint i) + rate (w i) • p i
  let c : X := fun j => ∑ i, b i j
  have eq (y) (l : side g y) (m : side k y) :
      ip c y = ∑ i, ((w i).a * ip (a i) y + (w i).c * ip (d (joint i)) y + rate (w i)*tilt y i) := by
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
  have sub (y) (l : side g y) (m : side k y) : ip c y ≤ net w y := by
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
  have exactness : ip c x = net w x := by
    rw [eq _ gx kx]
    apply sum_congr rfl;intro i _
    rw [ae,term,dd _ _ (de _)]
  rw [← exactness]
  have l := quadrantR ((m : ℝ) • c) g k w hw ag ak (by
    intro y a1 a2
    rw [ip_symm,ip_mul,ip_symm]
    exact mul_le_mul_of_nonneg_left (sub y a1 a2) hw.nn)
  by_contra! bad
  let s := (m*ip c x+3*r)/6
  have h : Budget s x := fun a ha => (hx a ha).trans (by unfold s;linarith)
  have e := l x s (by unfold s;linarith) h ⟨gx,kx⟩
  rw [ip_symm,ip_mul,ip_symm] at e
  unfold s at e;linarith

theorem low_price {w : Site → Weight} (hw : Cheap w) {x r} (hr : 0 ≤ r) (hx : Budget r x) :
    net w x ≤ 147/50*r := by
  have a : Tariff w (50/49) := by
    refine ⟨hw,by norm_num,by norm_num,?_,?_⟩
    · intro v hv
      exact (reserve w (all_ok hv) (extra hv)).imp_right (fun h => by linarith)
    intro f v hv
    exact (face_reserve w f hv).imp_right (fun h => by linarith)
  linarith [scaled_price a hr hx]
end
end OpenRecursion.Math.Loop
