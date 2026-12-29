import OpenRecursionMath.LoopCut
namespace OpenRecursion.Math.Loop
open Move Finset
noncomputable section

def chain : X → List X → Path
  | x, [] => .last x
  | x, y::ys => .more x (chain y ys)
def finish : X → List X → X
  | x, [] => x
  | _, y::ys => finish y ys

def block (x y : X) := [port x 4,port x 5,join (port x 2) (port y 0),join (port x 3) (port y 1)]
def blocks : X → List X → X → List Port
  | x, [], z => block x z
  | x, y::ys, z => block x y ++ blocks y ys z
def ringNodes : List X → List Port
  | [] => []
  | x::xs => blocks x xs x
def inside : X → List X → List Port
  | x, [] => [port x 4,port x 5]
  | x, y::ys => block x y ++ inside y ys

theorem seam (x xs z) : roots (blocks x xs z) = roots (inside x xs) +
    √(sq (join (port (finish x xs) 2) (port z 0))) +
    √(sq (join (port (finish x xs) 3) (port z 1))) := by
  induction xs generalizing x with
  | nil => simp [blocks,inside,block,finish,roots];ring
  | cons y ys ih =>
    have h := ih y
    simp only [blocks,finish,inside,roots,List.map_append,List.sum_append] at h ⊢
    linarith

theorem split_blocks (x xs y ys z) : roots (blocks x (xs ++ y::ys) z) =
    roots (blocks x xs y) + roots (blocks y ys z) := by
  induction xs generalizing x with
  | nil => simp [blocks,roots]
  | cons a as ih =>
    have h := ih a
    simp only [List.cons_append,blocks,roots,List.map_append,List.sum_append] at h ⊢
    linarith

theorem rotate (xs ys) : roots (ringNodes (xs++ys)) = roots (ringNodes (ys++xs)) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases ys with
    | nil => simp
    | cons y ys => rw [List.cons_append,List.cons_append,ringNodes,ringNodes,split_blocks,split_blocks,add_comm]

theorem realize {x xs a b y} (h : Attain (chain x xs) a b y) : ∃ z, walk (x::xs) (a,b) z y := by
  induction xs generalizing x a b y with
  | nil =>
    rw [chain,Attain] at h
    obtain ⟨t,rfl,rfl,rfl⟩ := h
    exact ⟨outgoing t,t,rfl,0,⟨rfl,rfl⟩,add_zero _⟩
  | cons u us ih =>
    rw [chain,Attain] at h
    obtain ⟨t,rfl,rfl,v,d,rfl⟩ := h
    obtain ⟨z,hz⟩ := ih d
    exact ⟨z,t,rfl,v,hz,rfl⟩

theorem rebate280 (w y) {δ r : ℝ} (d : δ ≤ 4*r) :
    3/280*(flag w + flag y)*δ ≤ 3/70*(flag w+flag y)*r := by
  rcases mark w with h|h <;> rcases mark y with k|k <;> rw [h,k] <;> linarith

theorem rebate (w y) {δ r : ℝ} (d : δ ≤ 4*r) :
    3/400*(flag w + flag y)*δ ≤ 3/100*(flag w+flag y)*r := by
  rcases mark w with h|h <;> rcases mark y with k|k <;> rw [h,k] <;> linarith

theorem carry280 (x xs) {c a p r δ} (h : Limit (chain x xs) c a p r) (hn : 0 ≤ δ)
    (small : ∀ u ∈ x::xs, δ ≤ osc u) (w v y z : Weight) :
    pay w (shift (port x 0) a) p + pay v (shift (port x 1) a) p +
    roots (inside x xs) + pay y (port (finish x xs) 2) 0 + pay z (port (finish x xs) 3) 0 +
    3/280*(flag w + (xs.length:ℝ) + flag y)*δ ≤ 3*r := by
  induction xs generalizing x c a p r w v with
  | nil =>
    have e : Envelope x c a 0 p 0 r := by
      intro t
      rw [chain] at h
      have d := h (left t) (value x t) (by rw [outputs]; exact mem_image.mpr ⟨t,by simp [choices],rfl⟩)
      simpa using d
    have m := discount280 e w v y z
    have d := rebate280 w y ((small x (by simp)).trans (allowance e))
    simp only [shift_zero] at m
    simp [inside,finish,roots];linarith only [m,d]
  | cons u us ih =>
    let l := chain u us
    let b := tiltOf (center l)
    let q := tiltOf (radius l)
    obtain ⟨j,j',hj,fj⟩ := match_fee (shift (port x 2) b) (shift (port u 0) (-b)) (-q)
    obtain ⟨k,k',hk,_⟩ := match_fee (shift (port x 3) b) (shift (port u 1) (-b)) (-q)
    rw [join_shift,neg_neg] at hj hk
    have d := ih u (summary l) (fun t ht => small t (List.mem_cons_of_mem _ ht)) j' k'
    rw [chain] at h
    have e := discount280 (head_box h) w v j k
    have t := rebate280 w j ((small x (by simp)).trans (allowance (head_box h)))
    have f := mul_le_mul_of_nonneg_right fj hn
    simp only [b,q,l,finish,inside,block,roots,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil,List.length_cons,Nat.cast_add,Nat.cast_one] at d hj hk ⊢
    linarith only [d,e,t,f,hj,hk]


theorem carry (x xs) {c a p r δ} (h : Limit (chain x xs) c a p r) (hn : 0 ≤ δ)
    (small : ∀ u ∈ x::xs, δ ≤ osc u) (w v y z : Weight) :
    pay w (shift (port x 0) a) p + pay v (shift (port x 1) a) p +
    roots (inside x xs) + pay y (port (finish x xs) 2) 0 + pay z (port (finish x xs) 3) 0 +
    3/400*(flag w + (xs.length:ℝ) + flag y)*δ ≤ 3*r := by
  have k := carry280 x xs h hn small w v y z
  have a : 0 ≤ flag w := by rcases mark w with m|m <;> norm_num [m]
  have b : 0 ≤ flag y := by rcases mark y with m|m <;> norm_num [m]
  linarith [show 0 ≤ (flag w + (xs.length:ℝ) + flag y)*δ by positivity]

theorem open_budget280 {x xs R δ} (h : OpenAt (x::xs) R) (hn : 0 ≤ δ)
    (small : ∀ u ∈ x::xs, δ ≤ osc u) :
    roots (ringNodes (x::xs)) + 3/280*((x::xs).length:ℝ)*δ ≤ 3*R := by
  have e : Limit (chain x xs) 0 0 0 R := by
    intro s u hu
    have a : Attain (chain x xs) false s u := (exact_outputs _ _ _ _).mp (by simpa using hu)
    obtain ⟨z,hz⟩ := realize a
    simpa using h _ _ _ hz
  obtain ⟨y,w,hw,fw⟩ := match_fee (port (finish x xs) 2) (port x 0) 0
  obtain ⟨z,v,hv,_⟩ := match_fee (port (finish x xs) 3) (port x 1) 0
  have m := carry280 x xs e hn small w v y z
  simp only [shift_zero,neg_zero] at m hw hv
  rw [ringNodes,seam,List.length_cons,Nat.cast_add,Nat.cast_one]
  linarith only [hw,hv,m,mul_le_mul_of_nonneg_right fw hn]

theorem open_budget {x xs R δ} (h : OpenAt (x::xs) R) (hn : 0 ≤ δ)
    (small : ∀ u ∈ x::xs, δ ≤ osc u) :
    roots (ringNodes (x::xs)) + 3/400*((x::xs).length:ℝ)*δ ≤ 3*R := by
  have k := open_budget280 h hn small
  linarith [show 0 ≤ ((x::xs).length:ℝ)*δ by positivity]


end
end OpenRecursion.Math.Loop
