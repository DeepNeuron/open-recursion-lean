import OpenRecursionMath.LoopReserve
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section
def project (x : X) := Glue.forget (Move.drop x)
def extend (x : Six.X) : X :=
  fun i => if h : i.val < 16 then x ⟨_,h⟩ else 0
theorem embed_flat (x) : Flat (extend x) := ⟨rfl,rfl⟩
theorem project_back {x : X} (e : Flat x) : extend (project x) = x := by
  funext i
  have u : ∀ j : Col, j.val < 16 ∨ j = 16 ∨ j = 17 := by native_decide
  rcases u i with h|rfl|rfl
  · unfold extend;rw [dif_pos h]; rfl
  · exact e.1.symm
  exact e.2.symm
theorem pairing (b x) : Move.ip b (extend x) = Six.ip (project b) x := by
  rw [← pad_drop (embed_flat x).2,ip_pad,Glue.ip,Glue.sum_col]
  rw [show Move.drop (extend x) 16 = 0 by rfl,mul_zero,zero_add]
  apply sum_congr rfl
  intro j _
  have u : Move.drop (extend x) (Glue.incl j) = x j := by
    change extend x (Glue.incl j).castSucc = _
    unfold extend
    rw [dif_pos (show (Glue.incl j).castSucc.val < 16 from j.isLt)]
    rfl
  rw [u]; rfl

theorem mass_ext (x i) : mass (extend x) i = Six.mass x i := by
  have m : ∀ i j, inc i (Fin.castSucc (n:=17) j) = Glue.inc i j := by native_decide
  have z : ∀ i, inc i 17 = false := by native_decide
  have t : Glue.forget (Move.drop (extend x)) = x := by
    funext j
    change extend x (Glue.incl j).castSucc = _
    unfold extend
    rw [dif_pos (show (Glue.incl j).castSucc.val < 16 from j.isLt)]
    rfl
  have a := Glue.local_mass (Move.drop (extend x)) i
  rw [t] at a
  rw [mass,sum18,← a];simp [m,z,Glue.square,Move.drop]

theorem tri_entry {v} (hv : Six.Orbit 11 v) (j : Six.Col) :
    (Six.point v j)^2 ≤ 1/16 := by
  induction hv generalizing j with
  | root =>
    have a : ∀ j, Six.seed 11 j ^ 2 ≤ 44100 := by native_decide
    have e : (Six.seed 11 j : ℝ)^2 ≤ 44100 := by exact_mod_cast a j
    simp only [Six.point,Six.liftZ,Pi.smul_apply,smul_eq_mul];linarith
  | act _ g ih =>
    rw [Six.point_step,Six.turn]
    split <;> simpa using ih (Six.src g j)

theorem small {w : Weight} (h : Low w) {x i} (a : mass x i = 1/4)
    (b : (x (joint i))^2 ≤ 1/16) : term w x i ≤ 2/5 := by
  rw [total] at a
  have t := fan_nn x i
  have e : (term w x i)^2 ≤ (2*w.a^2+w.c^2)*(fan x i/2 + x (joint i)^2) := by
    unfold term
    have q := sq_nonneg (2*w.a*|x (joint i)|-w.c*√(fan x i))
    nlinarith only [q,congrArg (fun r => w.c^2*r) (Real.sq_sqrt t),
       congrArg (fun r => w.a^2*r) (Real.sq_sqrt t),
       congrArg (fun r => w.c^2*r) (sq_abs (x (joint i))),
       congrArg (fun r => w.a^2*r) (sq_abs (x (joint i)))]
  unfold Low at h
  have d := mul_le_mul_of_nonneg_right h (show 0 ≤ fan x i/2 + x (joint i)^2 by positivity)
  nlinarith only [d,e,a,b]

theorem base_net {w} (hw : Cheap w) {v} (h : Six.Known v) :
    net w (extend (Six.point v)) ≤ 102/35 := by
  let x := extend (Six.point v)
  have z (i) : tilt x i = 0 := by
    simp only [tilt,(embed_flat (Six.point v)).1,(embed_flat (Six.point v)).2,
      show x 16 = 0 by rfl,show x 17 = 0 by rfl,abs_zero,ite_self]
  change net w x ≤ _
  simp only [net,z,mul_zero,add_zero]
  obtain ⟨s,o⟩ := h
  by_cases u : s = 11
  · subst s
    obtain ⟨i,hi⟩ := hw
    have a (k) : mass x k = 1/4 := (mass_ext _ _).trans ((Six.tri o).2.2 k)
    have b : (x (joint i))^2 ≤ 1/16 := by
      have e : ∀ i, (joint i).val < 16 := by native_decide
      unfold x extend; rw [dif_pos (e i)]; exact tri_entry o _
    have c := small hi (a i) b
    have r (j) : term (w j) x j ≤ 1/2 :=
      (weak _ _ _).trans (by rw [a,Real.sqrt_le_iff];norm_num)
    have q := sum_le_sum (s := univ) (fun j _ =>
      show term (w j) x j ≤ 1/2 - (if j=i then (3/35:ℝ) else 0) from by
        by_cases d : j=i
        · subst j;rw [if_pos rfl];linarith
        rw [if_neg d,sub_zero];exact r _)
    rw [sum_sub_distrib,sum_const,card_univ] at q
    norm_num [Site] at q
    linarith
  have l := Six.gap o u
  apply le_trans _ (l.trans (by norm_num))
  apply sum_le_sum;intro i _
  rw [← mass_ext]; exact weak _ _ _

theorem flat_scaled {w} (hw : Cheap w) {k : ℝ} (kp : 0 ≤ k) (ku : k ≤ 35/34) {b : X}
    (h : ∀ y, Flat y → ip b y ≤ k*net w y)
    {x r} (hr : 0 < r) (hx : Budget r x) (e : Flat x) : ip b x ≤ 3*r := by
  have z : Six.Box Six.rows (r⁻¹ • project x) := by
    intro u hu
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hu
    have a := drop_budget hx e.2 _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    rw [Glue.row_spec,show Move.drop x 16 = 0 from e.1,mul_zero,zero_add] at a
    rw [Six.ip_mul,Six.eval_row,← div_eq_inv_mul,div_le_iff₀ hr,one_mul]
    exact a
  obtain ⟨v,hv,hmax⟩ := Six.support _ z (project b)
  have m := h (extend (Six.point v)) (embed_flat _)
  rw [pairing] at m
  rw [Six.ip_mul,← div_eq_inv_mul,div_le_iff₀ hr] at hmax
  have a : Six.ip (project b) (Six.point v) ≤ 3 := by
    have m1 := mul_le_mul_of_nonneg_left (base_net hw hv) kp
    linarith
  rw [← project_back e,pairing]
  exact hmax.trans (mul_le_mul_of_nonneg_right a hr.le)
theorem flat_support {w} (hw : Cheap w) {b : X}
    (h : ∀ y, Flat y → ip b y ≤ (50/49)*net w y)
    {x r} (hr : 0 < r) (hx : Budget r x) (e : Flat x) : ip b x ≤ 3*r :=
  flat_scaled hw (by norm_num) (by norm_num) h hr hx e
end
end OpenRecursion.Math.Loop
