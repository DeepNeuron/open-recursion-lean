import OpenRecursionMath.SixMasks
namespace OpenRecursion.Math.Six
open Finset

def unpack (n : ℕ) : Z :=
  fun i => ((n >>> (8*i.val)) % 256 : ℕ) - (128 : ℤ)

def parse (s : String) := (s.trim.splitOn "\n").map fun l =>
  (l.splitOn " ").map fun p => p.toNat?.getD 0

def cuts (A R : List Z) (endTest : List Z → List ℕ → Bool) : List (List ℕ) → Bool
  | [] => false
  | [tags] => endTest R tags
  | []::_::_ => false
  | (n::t)::q::rest =>
    let h := unpack n
    let U := t.map unpack
    checkCut A R h U && cuts (h::A) (addRays h R U) endTest (q::rest)

def frame (a : List ℕ) (i : Col) := unpack (a.getD i.val 0)

def startOK (a b : Col → Z) : Bool :=
  decide (∀ i j, dot (a i) (b j) = if i = j then dot (a i) (b i) else 0) &&
  decide (∀ i, 0 < dot (a i) (b i)) &&
  decide (∀ i j, (∑ k, (40320 / dot (a k) (b k)) * b k i * a k j) =
      (if i = j then 40320 else 0 : ℤ))

theorem start_spec (a b : Col → Z) (h : startOK a b = true) :
    spans (List.ofFn a) ∧ covers (List.ofFn a) (List.ofFn b) := by
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have sp : spans (List.ofFn a) := by
    intro x hx
    funext i
    let u (k : Col) : ℤ := (40320 / dot (a k) (b k)) * b k i
    have cancel : (∑ k, (u k : ℝ) * ip (liftZ (a k)) x) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [hx _ (List.mem_ofFn.mpr ⟨k,rfl⟩),mul_zero]
    have col (j : Col) : (∑ k, (u k : ℝ) * liftZ (a k) j) =
        if i = j then 40320 else 0 := by
      have hc := congrArg (Int.cast (R := ℝ)) (h.2 i j)
      simpa only [u,liftZ,Int.cast_sum,Int.cast_mul,apply_ite,Int.cast_zero,Int.cast_ofNat] using hc
    simp only [ip,mul_sum,← mul_assoc] at cancel
    rw [sum_comm] at cancel
    simp_rw [← sum_mul, col, ite_mul,zero_mul] at cancel
    simp at cancel
    simpa using cancel
  refine ⟨sp,?_⟩
  intro x hx nx
  obtain ⟨w,hw,v⟩ := live sp hx nx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  have z (j : Col) : ip (liftZ (a j)) (liftZ (b i)) =
      if j = i then (dot (a j) (b j) : ℝ) else 0 := by
    rw [← dot_cast,h.1.1]; simp
  refine ⟨b i,List.mem_ofFn.mpr ⟨i,rfl⟩,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    rw [z]; split
    · exact_mod_cast (h.1.2 j).le
    exact le_rfl
  · intro bad
    have t := z i
    have nz := (h.1.2 i).ne'
    simp [bad,ip,Ne.symm nz] at t
    exact nz (by exact_mod_cast t.symm)
  intro u hu hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
  by_cases e : j = i
  · exact e.symm ▸ v
  simp [z,e] at hv

def aligned (v w r : Z) : Bool :=
  let y : Z := fun i => w i - v i
  let d := dot y r
  let c := dot r r
  decide (0 < d) && decide (∀ i, c * y i = d * r i)

def endpoints (v : Z) (dest : ℕ → Z) : List Z → List ℕ → Bool
  | [], [] => true
  | r::rs, k::ks => aligned v (dest k) r && endpoints v dest rs ks
  | _, _ => false

def solve (rows : List Z) (v : Z) (dest : ℕ → Z) (s : String) :=
  match parse s with
  | a::b::t =>
    let A := List.ofFn (frame a)
    let R := List.ofFn (frame b)
    let active := fun z => rows.contains (-z) && decide (dot z v = -840)
    startOK (frame a) (frame b) && A.all active &&
    (t.dropLast.all fun q => active (unpack (q.headD 0))) &&
    cuts A R (endpoints v dest) t
  | _ => false

noncomputable def point (v : Z) : X := (1/840 : ℝ) • liftZ v
def Box (rows : List Z) (x : X) := ∀ a ∈ rows, ip (liftZ a) x ≤ 1

theorem endpoints_spec {v : Z} {dest : ℕ → Z} {R : List Z} {T : List ℕ}
    (h : endpoints v dest R T = true) {r : Z} (hr : r ∈ R) {b : X}
    (hb : 0 < ip b (liftZ r)) : ∃ k, ip b (point v) < ip b (point (dest k)) := by
  induction R generalizing T with
  | nil => simp at hr
  | cons u R ih =>
    cases T with
    | nil => simp [endpoints] at h
    | cons k T =>
      simp only [endpoints,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with e|hmem
      · subst u
        let y : Z := fun i => dest k i - v i
        have ha : 0 < dot y r ∧ ∀ i, dot r r * y i = dot y r * r i := by
          simpa [aligned,y] using h.1
        have hy : liftZ y = liftZ (dest k) - liftZ v := by ext; simp [liftZ,y]
        have e : (dot r r : ℝ) • liftZ y = (dot y r : ℝ) • liftZ r := by
          ext i
          simp only [Pi.smul_apply,smul_eq_mul,liftZ]
          exact_mod_cast ha.2 i
        have gt : 0 < ip b ((dot r r : ℝ) • liftZ y) := by
          rw [e,ip_mul]; exact mul_pos (by exact_mod_cast ha.1) hb
        have rr : 0 ≤ (dot r r : ℝ) := by
          rw [dot_cast]
          exact sum_nonneg fun _ _ => mul_self_nonneg _
        rw [ip_mul,hy,ip_sub] at gt
        have t := pos_of_mul_pos_right gt rr
        refine ⟨k,?_⟩
        rw [point,point,ip_mul,ip_mul]
        exact mul_lt_mul_of_pos_left (sub_pos.mp t) (by norm_num)
      exact ih h.2 hmem

theorem cuts_spec {rows : List Z} {v : Z} {dest : ℕ → Z} {x b : X}
    (box : Box rows x) (imp : ip b (point v) < ip b x)
    (t : List (List ℕ)) (A R : List Z) (sp : spans A) (cov : covers A R)
    (ha : ∀ a ∈ A, -a ∈ rows ∧ dot a v = -840)
    (ht : ∀ q ∈ t.dropLast, -unpack (q.headD 0) ∈ rows ∧ dot (unpack (q.headD 0)) v = -840)
    (ok : cuts A R (endpoints v dest) t = true) :
    ∃ k, ip b (point v) < ip b (point (dest k)) := by
  induction t generalizing A R with
  | nil => simp [cuts] at ok
  | cons q t ih =>
    cases t with
    | nil =>
      have ax : admiss A (x - point v) := by
        intro a h
        obtain ⟨m,d⟩ := ha a h
        have t' := box _ m
        have neg : ip (liftZ (-a)) x = -ip (liftZ a) x := by simp [liftZ,ip,sum_neg_distrib]
        rw [neg] at t'
        rw [ip_sub,point,ip_mul,← dot_cast,d]
        push_cast
        linarith
      have u : 0 < ip b (x - point v) := by rw [ip_sub]; exact sub_pos.mpr imp
      obtain ⟨r,hr,_,_,_,p⟩ := ascend sp cov _ b ax (by intro z; rw [z] at u; simp [ip] at u) u.le
      exact endpoints_spec (T := q) (by simpa [cuts] using ok) hr (p u)
    | cons a t =>
      cases q with
      | nil => simp [cuts] at ok
      | cons n us =>
        simp only [cuts,Bool.and_eq_true] at ok
        rw [List.dropLast_cons_of_ne_nil (by simp)] at ht
        simp only [List.forall_mem_cons,List.headD_cons] at ht
        refine ih (unpack n::A) _ ?_ (checked_cut sp cov ok.1) ?_ ht.2 ok.2
        · exact fun y e => sp y fun j hj => e j (List.mem_cons_of_mem _ hj)
        simp only [List.forall_mem_cons]
        exact ⟨ht.1,ha⟩

theorem solve_spec {rows : List Z} {v : Z} {dest : ℕ → Z} {s : String}
    (ok : solve rows v dest s = true) {x b : X} (box : Box rows x)
    (imp : ip b (point v) < ip b x) :
    ∃ k, ip b (point v) < ip b (point (dest k)) := by
  unfold solve at ok
  split at ok
  · rename_i a b' t _
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
    have g := start_spec _ _ ok.1.1.1
    exact cuts_spec box imp t _ _ g.1 g.2 ok.1.1.2 ok.1.2 ok.2
  contradiction

end OpenRecursion.Math.Six
