import OpenRecursionMath.LatticeBound

/-! Endpoint transport, nonlinear feedback and six-sign row certificates.
The finite polytope traversal providing coverage is external. -/
namespace OpenRecursion.Math.Recurrent
open Finset Walsh LatticeBound
noncomputable section

abbrev Kernel (I : Type) := I → I → ℝ
variable {I : Type}

def dress (x : Cube I) (W : Kernel I) : Kernel I :=
  fun i j => Walsh.sign (x i) * Walsh.sign (x j) * W i j

variable [Fintype I]

/-- The state itself changes the next transport matrix. -/
def step (B A : Kernel I) (gain : ℝ) (Q : Kernel I) : Kernel I :=
  fun i j => B i j + ∑ k, (A i k + gain * Q i k) * Q k j

theorem transport (x : Cube I) (B A Q : Kernel I) (g : ℝ) :
    step (dress x B) (dress x A) g (dress x Q) = dress x (step B A g Q) := by
  funext i j
  simp only [step, dress, mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rcases sign_cases (x k) with h|h <;> rw [h] <;> ring

def run (B A : ℕ → Kernel I) (gain : ℕ → ℝ) : ℕ → Kernel I
  | 0 => fun _ _ => 0
  | t+1 => step (B t) (A t) (gain t) (run B A gain t)

/-- All physical inputs, arbitrary signed time-dependent matrices and
finite times. No convergence or small-gain hypothesis is needed. -/
theorem endpoint (x : Cube I) (B A : ℕ → Kernel I) (gain : ℕ → ℝ) (t : ℕ) :
    run (fun s => dress x (B s)) (fun s => dress x (A s)) gain t =
      dress x (run B A gain t) := by
  induction t with
  | zero => funext i j; simp [run, dress]
  | succ t ih => simp only [run, ih, transport]

/-- Every fixed linear readout is an explicit sum of pair monomials.
Repeated endpoints give constants. -/
theorem readout (x : Cube I) (B A : ℕ → Kernel I) (gain : ℕ → ℝ)
    (t : ℕ) (L : Kernel I) :
    (∑ i, ∑ j, L i j * run (fun s => dress x (B s))
      (fun s => dress x (A s)) gain t i j) =
    ∑ i, ∑ j, (L i j * run B A gain t i j) * (Walsh.sign (x i) * Walsh.sign (x j)) := by
  rw [endpoint]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold dress
  ring

/-- Numerators of the six incident squared loads and upper bounds on
their square roots in thousandths. Signs and permutations are immaterial. -/
structure Ticket where
  radius : ℕ
  loads : List ℕ
  fees : List ℕ

abbrev Site := Fin 6
def Ticket.mass (p : Ticket) (i : Site) := p.loads.getD i.val 0
def Ticket.fee (p : Ticket) (i : Site) := p.fees.getD i.val 0

def catalogue : List Ticket :=
  [⟨1, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
   ⟨12, [8, 8, 8, 8, 8, 20], [2829, 2829, 2829, 2829, 2829, 4473]⟩,
   ⟨2, [0, 0, 0, 2, 2, 2], [0, 0, 0, 1415, 1415, 1415]⟩,
   ⟨6, [0, 4, 4, 4, 4, 4], [0, 2000, 2000, 2000, 2000, 2000]⟩,
   ⟨4, [0, 2, 4, 4, 6, 6], [0, 1415, 2000, 2000, 2450, 2450]⟩,
   ⟨2, [0, 0, 2, 2, 2, 2], [0, 0, 1415, 1415, 1415, 1415]⟩,
   ⟨4, [2, 2, 2, 4, 4, 4], [1415, 1415, 1415, 2000, 2000, 2000]⟩,
   ⟨1, [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1000, 1000]⟩,
   ⟨6, [4, 4, 4, 8, 8, 8], [2000, 2000, 2000, 2829, 2829, 2829]⟩,
   ⟨8, [4, 8, 8, 16, 16, 20], [2000, 2829, 2829, 4000, 4000, 4473]⟩,
   ⟨12, [4, 28, 28, 28, 28, 36], [2000, 5292, 5292, 5292, 5292, 6000]⟩,
   ⟨4, [4, 4, 4, 4, 4, 4], [2000, 2000, 2000, 2000, 2000, 2000]⟩,
   ⟨4, [2, 2, 4, 4, 4, 4], [1415, 1415, 2000, 2000, 2000, 2000]⟩,
   ⟨10, [8, 10, 10, 22, 26, 26], [2829, 3163, 3163, 4691, 5100, 5100]⟩,
   ⟨8, [4, 4, 8, 8, 22, 22], [2000, 2000, 2829, 2829, 4691, 4691]⟩,
   ⟨14, [14, 14, 32, 32, 58, 58], [3742, 3742, 5657, 5657, 7616, 7616]⟩,
   ⟨8, [4, 4, 8, 14, 22, 22], [2000, 2000, 2829, 3742, 4691, 4691]⟩,
   ⟨6, [8, 8, 8, 8, 8, 8], [2829, 2829, 2829, 2829, 2829, 2829]⟩,
   ⟨8, [2, 8, 8, 16, 22, 22], [1415, 2829, 2829, 4000, 4691, 4691]⟩,
   ⟨8, [6, 8, 10, 14, 16, 16], [2450, 2829, 3163, 3742, 4000, 4000]⟩,
   ⟨6, [0, 10, 10, 10, 10, 10], [0, 3163, 3163, 3163, 3163, 3163]⟩,
   ⟨6, [2, 4, 8, 8, 10, 10], [1415, 2000, 2829, 2829, 3163, 3163]⟩,
   ⟨6, [4, 4, 6, 8, 8, 8], [2000, 2000, 2450, 2829, 2829, 2829]⟩,
   ⟨8, [8, 8, 8, 8, 16, 16], [2829, 2829, 2829, 2829, 4000, 4000]⟩,
   ⟨10, [10, 10, 22, 22, 24, 26], [3163, 3163, 4691, 4691, 4899, 5100]⟩,
   ⟨10, [8, 14, 20, 22, 24, 26], [2829, 3742, 4473, 4691, 4899, 5100]⟩]

def Good (p : Ticket) : Prop :=
  (∀ i : Site, 1000000 * p.mass i ≤ (p.fee i)^2) ∧
  p.fee 0 + p.fee 1 + p.fee 2 + p.fee 3 + p.fee 4 + p.fee 5 ≤ 3000*p.radius

instance (p : Ticket) : Decidable (Good p) := by unfold Good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem checked : ∀ p ∈ catalogue, Good p := by decide

theorem fee_budget (p : Ticket) (hp : p ∈ catalogue) :
    ∑ i : Site, (p.fee i : ℝ)/1000 ≤ 3 * (p.radius : ℝ) := by
  have h : ∑ i : Site, p.fee i ≤ 3000*p.radius := by
    have six : (univ : Finset Site) = {0,1,2,3,4,5} := by decide
    have h := (checked p hp).2
    rw [six]
    simpa +decide [add_assoc] using h
  have h' : ∑ i : Site, (p.fee i : ℝ) ≤ 3000*(p.radius : ℝ) := by exact_mod_cast h
  simp only [div_eq_mul_inv, ← sum_mul]
  linarith

variable {E : Type} [Fintype E]

/-- The sorted load list may be assigned to the six sites in any order. -/
theorem vertex (incident : Site → E → Prop) (v : E → ℝ) (p : Ticket)
    (hp : p ∈ catalogue) (perm : Equiv.Perm Site) (a : Site → E → ℝ)
    (split : ∀ e, ∑ i, a i e = 2*v e)
    (supp : ∀ i e, ¬incident i e → a i e = 0)
    (matchLoad : ∀ i, ∑ e, a i e ^ 2 = (p.mass (perm i) : ℝ)) :
    Certified incident v p.radius := by
  apply allocate incident v p.radius a (fun i => (p.fee (perm i) : ℝ)/1000) split supp
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro i
    rw [matchLoad i]
    have h : 1000000 * (p.mass (perm i) : ℝ) ≤ (p.fee (perm i) : ℝ)^2 := by
      exact_mod_cast (checked p hp).1 (perm i)
    linarith
  · exact le_trans (le_of_eq (Equiv.sum_comp perm (fun i => (p.fee i : ℝ)/1000)))
      (fee_budget p hp)

/-- The coverage hypothesis is the only polytope step. The point is
given as a nonnegative combination of primitive vertices at their radii. -/
theorem score {J : Type} [Fintype J] (incident : Site → E → Prop)
    (p : J → Ticket) (hp : ∀ j, p j ∈ catalogue)
    (v : J → E → ℝ) (perm : J → Equiv.Perm Site) (a : J → Site → E → ℝ)
    (split : ∀ j e, ∑ i, a j i e = 2*v j e)
    (supp : ∀ j i e, ¬incident i e → a j i e = 0)
    (matchLoad : ∀ j i, ∑ e, a j i e ^ 2 = ((p j).mass (perm j i) : ℝ))
    (c : J → ℝ) (nn : ∀ j, 0 ≤ c j)
    (w : E → ℝ) (R t : ℝ) (ht : 0 ≤ t)
    (cover : w = fun e => ∑ j, c j * v j e)
    (radius : R = ∑ j, c j * (p j).radius)
    (loads : ∀ i, ∀ y : E → ℝ, (∀ e, ¬incident i e → y e = 0) →
      (∀ e, incident i e → y e = w e) → ∑ e, y e ^ 2 ≤ t^2)
    (pos : 0 < ∑ e, w e ^ 2) :
    16/9 ≤ 4*t^2*R^2 / (∑ e, w e^2)^2 := by
  have cert : Certified incident w R := by
    rw [cover, radius]
    exact combine incident v (fun j => (p j).radius) c nn fun j =>
      vertex incident (v j) (p j) (hp j) (perm j) (a j) (split j) (supp j) (matchLoad j)
  have h := cert w t ht loads
  simp_rw [← sq] at h
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) pos.le) h 2
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  linarith only [hh]


section Program
variable [DecidableEq I]

/-- A signed permutation can consist of several disjoint twisted rings. -/
def seed (σ : Equiv.Perm I) (s : I → ℝ) : Kernel I :=
  fun i j => if j = σ i then s i else 0

def program (σ : Equiv.Perm I) (s : I → ℝ) (W : Kernel I) (g : ℝ) : Kernel I :=
  fun i k => (W i (σ k) - seed σ s i (σ k)) * s k - g * seed σ s i k

/-- With unrestricted static transport, two ticks can realize any target
matrix. This is an expressivity result, not a search for a target. -/
theorem two_ticks (σ : Equiv.Perm I) (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (W : Kernel I) (g : ℝ) :
    run (fun _ => seed σ s) (fun _ => program σ s W g) (fun _ => g) 2 = W := by
  funext i j
  obtain ⟨l,rfl⟩ := σ.surjective j
  have one : run (fun _ => seed σ s) (fun _ => program σ s W g)
      (fun _ => g) 1 = seed σ s := by
    funext a b
    simp [run,step]
  rw [run,one]
  unfold step
  rw [sum_eq_single l]
  · unfold program
    rw [show seed σ s l (σ l) = s l by simp [seed]]
    rcases hs l with h|h <;> rw [h] <;> ring
  · intro k _ hk
    simp [seed, σ.injective.eq_iff, Ne.symm hk]
  · simp

end Program

def rings : Equiv.Perm Site where
  toFun i := i + 2
  invFun i := i + 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

def orientation (i : Site) : ℝ := if i.val % 2 = 0 then 1 else -1

def target (i j : Site) : ℝ :=
  if j.val / 2 = (i.val / 2 + 1) % 3 then orientation j
  else if i.val / 2 = (j.val / 2 + 1) % 3 then orientation i
  else 0

def planted (x : Cube (Triangle.Bit 1)) : ℝ :=
  let z := fun i => x (0,i)
  let B := seed rings orientation
  let A := program rings orientation target 1
  (∑ i, ∑ j, run (fun _ => dress z B) (fun _ => dress z A) (fun _ => 1) 2 i j)/8

private lemma six (f : Site → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (univ : Finset Site) = {0,1,2,3,4,5} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]
  ring

set_option maxHeartbeats 1000000 in
theorem planted_eq : planted = Triangle.value 1 := by
  have hs (i : Site) : orientation i = 1 ∨ orientation i = -1 := by
    unfold orientation
    split <;> simp
  funext x
  unfold planted
  dsimp only
  rw [endpoint, two_ticks rings orientation hs target 1, Triangle.value_eq]
  rw [show (univ : Finset (Fin 1)) = {0} by decide, sum_singleton]
  simp only [six, dress, Triangle.block, Triangle.bitSign, Triangle.gate,
    Triangle.plus, Triangle.minus]
  simp +decide [target, orientation]
  ring

theorem attained :
    (∀ x, -1 ≤ planted x ∧ planted x ≤ 1) ∧
    (∀ i, 4 * influence planted i / (variance planted)^2 = 16/9) := by
  rw [planted_eq]
  refine ⟨Triangle.bounded (by decide), fun i => ?_⟩
  rw [Triangle.influence_formula (by decide), Triangle.variance_formula (by decide)]
  norm_num

end
end OpenRecursion.Math.Recurrent
