module
public import StandaloneValidHeaderTwoLoop

@[expose] public section

/-! Written protected-input/full-size/nonnegative assertions and the
actual m=len(masses)+2 scalar control. No terminal role is normalized. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoCheckedRows (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → Option Int) :
    FiniteWeightedTable (Nat × Nat × List Nat) → Int → Option Int
  | [], total => some total
  | entry :: rows, total =>
    if entry.fst.snd.snd.length + 2 = ordinary.length + 2 then
      if entry.fst = (a, b, ordinary) ∧ entry.snd = 1 then
        standaloneValidHeaderTwoCheckedRows a b ordinary child rows total
      else none
    else match child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd with
      | none => none
      | some value => standaloneValidHeaderTwoCheckedRows a b ordinary child rows
          (total + standaloneValidHeaderSomeSign ((ordinary.length + 2) - (entry.fst.snd.snd.length + 2)) *
            entry.snd * value)

theorem standalone_valid_header_two_checked_rows_success (a b : Nat) (ordinary : List Nat)
    (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary)
    (child : Nat → Nat → List Nat → Option Int) (rows : FiniteWeightedTable (Nat × Nat × List Nat))
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary)
    (success : ∀ entry ∈ rows, entry.fst.snd.snd.length ≠ ordinary.length →
      ∃ value, child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd = some value) (total : Int) :
    standaloneValidHeaderTwoCheckedRows a b ordinary child rows total =
      some (standaloneValidHeaderTwoRows ordinary (fun first second word => (child first second word).getD 0) rows total) := by
  induction rows generalizing total with
  | nil => rfl
  | cons entry rows ih =>
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderTwoAssemblies a b ordinary :=
      fun row member => support row (List.mem_cons_of_mem entry member)
    have tailSuccess : ∀ row ∈ rows, row.fst.snd.snd.length ≠ ordinary.length →
        ∃ value, child row.fst.fst row.fst.snd.fst row.fst.snd.snd = some value :=
      fun row member => success row (List.mem_cons_of_mem entry member)
    by_cases full : entry.fst.snd.snd.length = ordinary.length
    · have sourceFull : entry.fst.snd.snd.length + 2 = ordinary.length + 2 := by omega
      have assertion := standalone_valid_header_two_full_size_assertion a b ordinary orderedRoots ordered entry
        (support entry (List.mem_cons_self)) full
      rw [standaloneValidHeaderTwoCheckedRows, ite_eq_left sourceFull, ite_eq_left assertion,
        standaloneValidHeaderTwoRows, ite_eq_left full]
      exact ih tailSupport tailSuccess total
    · have sourceProper : entry.fst.snd.snd.length + 2 ≠ ordinary.length + 2 := by omega
      obtain ⟨value, computed⟩ := success entry (List.mem_cons_self) full
      rw [standaloneValidHeaderTwoCheckedRows, ite_eq_right sourceProper, computed,
        standaloneValidHeaderTwoRows, ite_eq_right full]
      simp only [computed, Option.getD_some]
      exact ih tailSupport tailSuccess _

def standaloneValidHeaderTwoCheckedStep (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → Option Int) : Option Int :=
  if 0 < a ∧ a ≤ b ∧ ordinary = sortedMassList ordinary then
    match standaloneValidHeaderTwoCheckedRows a b ordinary child (standaloneValidHeaderTwoAssemblies a b ordinary)
        ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum with
    | none => none
    | some total => if 0 ≤ total then some total else none
  else none

theorem standalone_valid_header_two_checked_step_count (a b : Nat) (ordinary : List Nat)
    (positive : 0 < a) (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary)
    (child : Nat → Nat → List Nat → Option Int)
    (models : ∀ entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary,
      entry.fst.snd.snd.length ≠ ordinary.length → child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd =
        some (listTwoHeaderMass entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd : Int)) :
    standaloneValidHeaderTwoCheckedStep a b ordinary child = some (listTwoHeaderMass a b ordinary : Int) := by
  have success : ∀ entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary,
      entry.fst.snd.snd.length ≠ ordinary.length → ∃ value,
        child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd = some value := by
    intro entry member proper
    exact ⟨_, models entry member proper⟩
  have rows := standalone_valid_header_two_checked_rows_success a b ordinary orderedRoots ordered child
    (standaloneValidHeaderTwoAssemblies a b ordinary) (fun _ member => member) success
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum
  have scalar := standalone_valid_header_two_step_count a b ordinary
    (fun first second word => (child first second word).getD 0) (by
      intro entry member proper
      rw [models entry member proper, Option.getD_some])
  change standaloneValidHeaderTwoCheckedRows a b ordinary child (standaloneValidHeaderTwoAssemblies a b ordinary)
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum = some (standaloneValidHeaderTwoStep a b ordinary
      (fun first second word => (child first second word).getD 0)) at rows
  rw [scalar] at rows
  rw [standaloneValidHeaderTwoCheckedStep, ite_eq_left ⟨positive, orderedRoots, ordered.symm⟩, rows]
  dsimp only
  rw [ite_eq_left (Int.natCast_nonneg _)]

end ReducibleFlow.Formal

