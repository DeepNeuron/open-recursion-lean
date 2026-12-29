import OpenRecursionMath.MoveChain
namespace OpenRecursion.Math.Move
noncomputable section

def four (v : Z) : X := (1/4 : ℝ) • liftZ v
def testValue (v : Z) (t : Input) := dot (row t false) v
theorem four_eval (v : Z) (t) (h : v 16 = 0 ∧ v 17 = 0) :
    value (four v) t = (testValue v t : ℝ)/4 := by
  have e := raw (four v) t false
  have a : four v 16 = 0 ∧ four v 17 = 0 := by simp [four,liftZ,h.1,h.2]
  rw [a.1,a.2,mul_zero,mul_zero,sub_zero,sub_zero,show sign false = 1 by rfl,one_mul] at e
  rw [← e,four,ip_mul,← dot_cast,testValue];ring

def spokeZ (v : Z) (i : Site) : ℤ := ∑ j, if filterRow i j then (v j)^2 else 0
theorem port_data (v i) : port (four v) i =
    ⟨(v (joint i) : ℝ)/4,(spokeZ v i : ℝ)/16,by
      have e : 0 ≤ spokeZ v i := Finset.sum_nonneg fun _ _ => by split <;> positivity
      positivity⟩ := by
  have e : fan (four v) i = (spokeZ v i : ℝ)/16 := by
    simp only [fan,four,Pi.smul_apply,smul_eq_mul,liftZ,spokeZ,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    split <;> push_cast <;> ring
  simp [port,e]; simp [four,liftZ];ring

def triangle : Z := ![0,1,-1,1,1,1,-1,-1,-1,0,1,-1,1,-1,0,0,0,0]
theorem sharp : Bounded (.last (four triangle)) ∧ score (.last (four triangle)) = 16/9 := by
  constructor
  · intro a b y h
    rw [Attain] at h
    obtain ⟨t,_,_,rfl⟩ := h
    have e : ∀ t, |testValue triangle t| ≤ 4 := by native_decide
    rw [four_eval _ _ (by native_decide),abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
      div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast e t
  have m : ∀ i, load triangle i = 4 := by native_decide
  have q (i) : sq (port (four triangle) i) = 1/4 := by
    unfold sq port; dsimp only
    rw [← total]
    have r : mass (four triangle) i = (load triangle i : ℝ)/16 := by
      simp only [mass,four,Pi.smul_apply,smul_eq_mul,liftZ,load,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro j _
      split <;> push_cast <;> ring
    rw [r,m];norm_num
  norm_num [score,maxSq,V,nodes,first,body,q]

def entry : Z := ![0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0]
def bridge : Z := ![1,-1,-1,0,0,-1,-1,0,0,-1,0,0,0,0,0,0,0,0]
def exitGate : Z := ![0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]
def examplePath : Path := .more (four entry) (.more (four bridge) (.last (four exitGate)))

theorem active_bounded : Bounded examplePath := by
  have A : ∀ t, |testValue entry t| ≤ 1 - (if right t then -1 else 1) := by native_decide
  have B : ∀ t, |testValue bridge t| ≤ 2 + (if left t then -1 else 1) + (if right t then -1 else 1) := by native_decide
  have C : ∀ t, |testValue exitGate t| ≤ 1 - (if left t then -1 else 1) := by native_decide
  intro a b y h
  simp only [examplePath,Attain] at h
  obtain ⟨t,_,_,z,⟨u,ua,ub,r,⟨v,va,vb,rfl⟩,rfl⟩,rfl⟩ := h
  have a1 := A t
  have b1 := B u
  have c1 := C v
  rw [show left u = right t by rw [left,ua,ub];rfl] at b1
  rw [show left v = right u by rw [left,va,vb];rfl] at c1
  have m : |testValue entry t + testValue bridge u + testValue exitGate v| ≤ 4 :=
    (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  rw [four_eval _ _ (by native_decide),four_eval _ _ (by native_decide),four_eval _ _ (by native_decide),
     ← add_div,← add_div,← add_assoc,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
     div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast m

theorem active_score : score examplePath = 64/25 := by
  have e : ∀ i, spokeZ entry i = if i = 4 then 2 else if i = 2 ∨ i = 3 then 1 else 0 := by native_decide
  have f : ∀ i, spokeZ bridge i = if i = 4 ∨ i = 5 then 0 else 2 := by native_decide
  have g : ∀ i, spokeZ exitGate i = if i = 4 then 2 else if i = 0 ∨ i = 1 then 1 else 0 := by native_decide
  have a : ∀ i, entry (joint i) = 0 ∧ exitGate (joint i) = 0 := by native_decide
  have b : ∀ i, bridge (joint i) = if i = 0 ∨ i = 1 then 1 else if i = 2 ∨ i = 3 then -1 else 0 := by native_decide
  simp only [score,V,maxSq,nodes,first,examplePath,body,port_data,join,sq,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,e,f,g,b,(a _).1,(a _).2]
  simp (config := {decide := true})
  norm_num

/-- Unpriced local bound fails, although the matching prices exist. -/
theorem unpriced_fails : Budget (1/2) (tune (four bridge) 0 0 0 (1/4) (1/4)) ∧
    3*(1/2) < roots (nodes (.last (four bridge))) := by
  constructor
  · apply budget;intro t
    have e : ∀ t, |testValue bridge t| ≤ 2 + (if left t then -1 else 1) + (if right t then -1 else 1) := by
      native_decide
    have h := e t
    rw [four_eval _ _ (by native_decide)]
    have j : |(testValue bridge t : ℝ)| ≤ 2 + sign (left t) + sign (right t) := by
      unfold sign Walsh.sign
      exact_mod_cast h
    rw [add_zero,zero_mul,add_zero,zero_mul,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have m : ∀ i, load bridge i = if i = 4 ∨ i = 5 then 0 else 3 := by native_decide
  have q (i) : sq (port (four bridge) i) = (load bridge i : ℝ)/16 := by
    unfold sq port; dsimp only
    rw [← total]
    simp only [mass,four,Pi.smul_apply,smul_eq_mul,liftZ,load,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    split <;> push_cast <;> ring
  simp only [roots,nodes,first,body,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,q,m]
  simp (config := {decide := true})
  rw [show √(16:ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]

end
end OpenRecursion.Math.Move
