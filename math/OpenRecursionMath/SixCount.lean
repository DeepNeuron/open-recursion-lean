import OpenRecursionMath.SixBounds

namespace OpenRecursion.Math.Six
open Finset
set_option maxHeartbeats 0
abbrev Index := Fin 960

def tags := ((parse (include_str "SixData/tight.txt")).headD []).toArray
def code (i : Index) := tags[i.val]?.getD 0
def table := Array.ofFn fun i : Index => Array.ofFn (dest (code i))
def entry (i : Index) : Z := fun j => ((table[i.val]?.getD #[])[j.val]?).getD 0
def transitions := ((parse (include_str "SixData/moves.txt")).map List.toArray).toArray
def nextIdx (i : Index) (g : Move) : Index :=
  ⟨(((transitions[i.val]?.getD #[])[g.val]?).getD 0)%960, by omega⟩

theorem entry_mem (i : Index) : Orbit 11 (entry i) := by
  have test : ∀ i, entry i = dest (code i) ∧ (⟨code i % 26,by omega⟩ : Seed) = 11 := by
    native_decide
  rw [(test i).1,dest,(test i).2]
  exact walk_mem .root _ _

theorem complete {v} (h : Orbit 11 v) : ∃ i, entry i = v := by
  induction h with
  | root => exact ⟨523,by native_decide⟩
  | act _ g ih =>
    obtain ⟨i,rfl⟩ := ih
    have test : ∀ i g, entry (nextIdx i g) = step g (entry i) := by native_decide
    exact ⟨_,test i g⟩

def fingerprint (v : Z) := ∑ j, (v j + 210) * (3 : ℤ) ^ j.val

theorem entry_inj : Function.Injective entry := by
  have h : (List.ofFn (fun i => fingerprint (entry i))).Nodup := by native_decide
  exact fun _ _ e => List.nodup_ofFn.mp h (congrArg fingerprint e)

theorem point_inj : Function.Injective point := by
  intro u v h
  funext i
  have t := congrFun h i
  simpa [point,liftZ] using t

theorem count : ∃ f : Fin 960 → X, Function.Injective f ∧ ∀ x, Tight x ↔ ∃ i, f i = x := by
  refine ⟨point ∘ entry,point_inj.comp entry_inj,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨v,h,rfl⟩
    obtain ⟨i,rfl⟩ := complete h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,entry_mem i,rfl⟩

theorem overlap {u v} (hu : Orbit 11 u) (hv : Orbit 11 v) (hne : u ≠ v) :
    ip (point u) (point v) ≤ 9/16 := by
  induction hu generalizing v with
  | root =>
    obtain ⟨i,rfl⟩ := complete hv
    have h : ∀ i, seed 11 ≠ entry i → dot (seed 11) (entry i) ≤ 396900 := by native_decide
    have z : (dot (seed 11) (entry i) : ℝ) ≤ 396900 := by exact_mod_cast h i hne
    rw [ip_point]; linarith
  | @act u hu g ih =>
    rw [point_step,exchange,← point_step]
    apply ih (.act hv g)
    intro e
    apply hne
    rw [e]
    apply point_inj
    rw [point_step,point_step,twice]

end OpenRecursion.Math.Six
