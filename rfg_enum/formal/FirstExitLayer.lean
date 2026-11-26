module
public import FiniteLabeling

@[expose] public section

/-! Executable first-hit index for physical ancestor-layer hit words.
Its complete empty/settled/earlier contracts hold for arbitrary depth. -/
namespace ReducibleFlow.Formal

def firstExitLayer : (depth : Nat) → (Fin depth → Bool) → Option (Fin depth)
  | 0, _ => none
  | depth + 1, hit => if hit 0 = true then some 0 else
      (firstExitLayer depth (fun i => hit i.succ)).map Fin.succ

theorem first_exit_layer_none (depth : Nat) (hit : Fin depth → Bool) :
    firstExitLayer depth hit = none ↔ ∀ i, hit i = false := by
  induction depth with
  | zero => simp [firstExitLayer]
  | succ depth ih =>
    by_cases first : hit 0 = true
    · rw [firstExitLayer, ite_eq_left first]
      simp only [Option.some_ne_none, false_iff]
      intro all
      have empty := all 0
      rw [first] at empty
      cases empty
    · have zeroFalse : hit 0 = false := by cases seen : hit 0 <;> simp_all
      rw [firstExitLayer, ite_eq_right first, Option.map_eq_none_iff, ih]
      constructor
      · intro all i
        cases i using Fin.cases with
        | zero => exact zeroFalse
        | succ i => exact all i
      · intro all i
        exact all i.succ

theorem first_exit_layer_some (depth : Nat) (hit : Fin depth → Bool) (i : Fin depth)
    (found : firstExitLayer depth hit = some i) :
    hit i = true ∧ ∀ j, j.val < i.val → hit j = false := by
  induction depth with
  | zero => exact Fin.elim0 i
  | succ depth ih =>
    by_cases first : hit 0 = true
    · rw [firstExitLayer, ite_eq_left first] at found
      have same : (0 : Fin (depth + 1)) = i := Option.some.inj found
      rw [← same]
      exact ⟨first, fun j before => False.elim (by change j.val < 0 at before; omega)⟩
    · have zeroFalse : hit 0 = false := by cases seen : hit 0 <;> simp_all
      rw [firstExitLayer, ite_eq_right first] at found
      cases earlier : firstExitLayer depth (fun j => hit j.succ) with
      | none => simp only [earlier, Option.map_none] at found; cases found
      | some k =>
        have same : k.succ = i := Option.some.inj (by simpa only [earlier, Option.map_some] using found)
        rw [← same]
        obtain ⟨settled, absent⟩ := ih (fun j => hit j.succ) k earlier
        refine ⟨settled, ?_⟩
        intro j before
        cases j using Fin.cases with
        | zero => exact zeroFalse
        | succ j => exact absent j (by change j.val + 1 < k.val + 1 at before; omega)

end ReducibleFlow.Formal

