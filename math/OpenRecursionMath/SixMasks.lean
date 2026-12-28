import OpenRecursionMath.SixCone

/-! A four-byte lookup checks millions of support inclusions. Bit j of
each result refers to the same j-th candidate direction in every table. -/
namespace OpenRecursion.Math.Six
open Finset

def bits {α : Type} (p : α → Bool) : List α → ℕ
  | [] => 0
  | a::as => Nat.bit (p a) (bits p as)

theorem bit_spec {α : Type} (p : α → Bool) (l : List α) (j : ℕ) :
    (bits p l).testBit j = true ↔ ∃ a, l[j]? = some a ∧ p a = true := by
  induction l generalizing j with
  | nil => simp [bits]
  | cons a l ih =>
    cases j with
    | zero => simp [bits, Nat.testBit_bit_zero]
    | succ j => simpa only [bits, Nat.testBit_bit_succ, List.getElem?_cons_succ] using
        (show (Nat.bit (p a) (bits p l)).testBit j.succ = true ↔ _ from
          (Nat.testBit_bit_succ j _ _).symm ▸ ih j)

def byte (n k : ℕ) := (n >>> k) % 256
def tab (M : List ℕ) (k : ℕ) : Array ℕ :=
  let L := M.map fun m => byte m k
  Array.ofFn fun b : Fin 256 => bits (fun m => m &&& b.val == m) L

@[inline] def readByte (t : Array ℕ) (n k : ℕ) :=
  if h : byte n k < t.size then t[byte n k] else 0

theorem read_spec (M : List ℕ) (n k j : ℕ)
    (h : (readByte (tab M k) n k).testBit j = true) :
    ∃ m, M[j]? = some m ∧ byte m k &&& byte n k = byte m k := by
  unfold readByte at h
  split at h
  · simp only [tab, Array.getElem_ofFn, bit_spec, beq_iff_eq, List.getElem?_map] at h
    cases he : M[j]? with
    | none => simp [he] at h
    | some m => exact ⟨m,rfl,by simpa [he] using h⟩
  simp at h

@[inline] def query (a b c d : Array ℕ) (n : ℕ) : Bool :=
  (readByte a n 0 &&& readByte b n 8 &&& readByte c n 16 &&& readByte d n 24) != 0

def supports (P N M : List ℕ) : Bool :=
  let a := tab M 0
  let b := tab M 8
  let c := tab M 16
  let d := tab M 24
  P.all fun p => N.all fun n => query a b c d (p ||| n)

theorem byte_sub {m n k : ℕ} (e : byte m k &&& byte n k = byte m k)
    (i : ℕ) (lo : k ≤ i) (hi : i < k+8) (hm : m.testBit i = true) : n.testBit i = true := by
  have v := congrArg (fun z : ℕ => z.testBit (i-k)) e
  have l : i-k < 8 := by omega
  unfold byte at v
  dsimp only at v
  rw [show 256 = 2^8 by decide, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at v
  simpa [
    Nat.testBit_shiftRight, Nat.add_sub_of_le lo, l, hm] using v

theorem supports_spec {P N M : List ℕ} (h : supports P N M = true) {p n : ℕ}
    (hp : p ∈ P) (hn : n ∈ N) :
    ∃ m ∈ M, ∀ i < 32, m.testBit i = true → (p ||| n).testBit i = true := by
  simp only [supports,List.all_eq_true,query,bne_iff_ne] at h
  have somebit (x : ℕ) (hx : x ≠ 0) : ∃ i, x.testBit i = true := by
    by_contra! bad
    exact hx (Nat.eq_of_testBit_eq fun i => by simpa using bad i)
  obtain ⟨j,hj⟩ := somebit _ (h _ hp _ hn)
  simp only [Nat.testBit_and, Bool.and_eq_true] at hj
  obtain ⟨m,hm,e⟩ := read_spec _ _ _ _ hj.1.1.1
  have aux (k : ℕ) (q : (readByte (tab M k) (p ||| n) k).testBit j = true) :
      byte m k &&& byte (p ||| n) k = byte m k := by
    obtain ⟨m',hm',v⟩ := read_spec _ _ _ _ q
    rw [hm] at hm'
    exact Option.some.inj hm' ▸ v
  refine ⟨m,List.mem_of_getElem? hm,fun i hi hmi => ?_⟩
  by_cases l : i < 8
  · exact byte_sub e i (by omega) (by omega) hmi
  by_cases l' : i < 16
  · exact byte_sub (aux 8 hj.1.1.2) i (by omega) (by omega) hmi
  by_cases l'' : i < 24
  · exact byte_sub (aux 16 hj.1.2) i (by omega) (by omega) hmi
  exact byte_sub (aux 24 hj.2) i (by omega) (by omega) hmi

def mask (A : List Z) (r : Z) := bits (fun a => decide (0 < dot a r)) A

def validRay (A : List Z) (r : Z) : Bool :=
  (A.all fun a => decide (0 ≤ dot a r)) && decide (∃ i, r i ≠ 0)

theorem ray_spec {A : List Z} {r : Z} (h : validRay A r = true) : good A r := by
  simp only [validRay, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  constructor
  · intro a ha
    rw [← dot_cast]
    exact_mod_cast h.1 a ha
  obtain ⟨i,hi⟩ := h.2
  intro z
  exact hi (by simpa [liftZ] using congrFun z i)

def addRays (h : Z) (R U : List Z) := U ++ R.filter fun r => decide (0 ≤ dot h r)

def checkCut (A R : List Z) (h : Z) (U : List Z) : Bool :=
  let M := mask A
  let pos := (R.filter fun p => decide (0 < dot h p)).map M
  let neg := (R.filter fun n => decide (dot h n < 0)).map M
  let mid := U ++ R.filter fun r => decide (dot h r = 0)
  decide (A.length ≤ 32) &&
    (mid.all fun r => validRay A r && decide (dot h r = 0)) &&
    supports pos neg (mid.map M)

theorem checked_cut {A R U : List Z} {h : Z} (sp : spans A) (cov : covers A R)
    (ok : checkCut A R h U = true) : covers (h::A) (addRays h R U) := by
  simp only [checkCut, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  apply cut sp cov
  · intro r hr w
    simp [addRays,hr,w]
  intro p hp vp n hn vn
  obtain ⟨m,hm,w⟩ := supports_spec ok.2 (p := mask A p) (n := mask A n)
    (List.mem_map.mpr ⟨p,by simp [hp,vp],rfl⟩)
    (List.mem_map.mpr ⟨n,by simp [hn,vn],rfl⟩)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨g,z⟩ := ok.1.2 r hr
  have gr := ray_spec g
  refine ⟨r,?_,⟨?_,gr.2⟩,z,?_⟩
  · simp [addRays,z] at hr ⊢
    exact hr
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|j
    · rw [← dot_cast,z]; simp
    exact gr.1 a j
  intro a ha v
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  have il : i < A.length := by
    by_contra! h'
    simp [List.getElem?_eq_none h'] at hi
  have b := w i (lt_of_lt_of_le il ok.1.1)
  simp [mask,Nat.testBit_or,bit_spec,hi,v] at b
  exact b

end OpenRecursion.Math.Six
