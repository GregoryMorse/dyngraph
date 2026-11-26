module
public import StandaloneValidHeaderSomeLoop

@[expose] public section

/-! The actual full-size assertion/continue and child call before +=,
with the written final nonnegative assertion. Failure is an undefined
result, not a fabricated integer graph count. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSomeCheckedRows (weights : List Nat) (child : List Nat → Option Int) :
    FiniteWeightedTable (List Nat) → Int → Option Int
  | [], total => some total
  | entry :: rows, total =>
    if entry.fst.length = weights.length then
      if entry.fst = weights ∧ entry.snd = 1 then
        standaloneValidHeaderSomeCheckedRows weights child rows total
      else none
    else match child entry.fst with
      | none => none
      | some value => standaloneValidHeaderSomeCheckedRows weights child rows
          (total + standaloneValidHeaderSomeSign (weights.length - entry.fst.length) * entry.snd * value)

theorem standalone_valid_header_some_checked_rows_success (weights : List Nat)
    (ordered : sortedMassList weights = weights) (child : List Nat → Option Int)
    (rows : FiniteWeightedTable (List Nat))
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderAssemblies weights)
    (success : ∀ entry ∈ rows, entry.fst.length ≠ weights.length → ∃ value, child entry.fst = some value)
    (total : Int) :
    standaloneValidHeaderSomeCheckedRows weights child rows total =
      some (standaloneValidHeaderSomeRows weights (fun word => (child word).getD 0) rows total) := by
  induction rows generalizing total with
  | nil => rfl
  | cons entry rows ih =>
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderAssemblies weights :=
      fun row member => support row (List.mem_cons_of_mem entry member)
    have tailSuccess : ∀ row ∈ rows, row.fst.length ≠ weights.length → ∃ value, child row.fst = some value :=
      fun row member => success row (List.mem_cons_of_mem entry member)
    by_cases full : entry.fst.length = weights.length
    · have assertion := standalone_valid_header_some_full_size_assertion weights ordered entry
        (support entry (List.mem_cons_self)) full
      rw [standaloneValidHeaderSomeCheckedRows, ite_eq_left full, ite_eq_left assertion,
        standaloneValidHeaderSomeRows, ite_eq_left full]
      exact ih tailSupport tailSuccess total
    · obtain ⟨value, computed⟩ := success entry (List.mem_cons_self) full
      rw [standaloneValidHeaderSomeCheckedRows, ite_eq_right full, computed,
        standaloneValidHeaderSomeRows, ite_eq_right full]
      change standaloneValidHeaderSomeCheckedRows weights child rows
        (total + standaloneValidHeaderSomeSign (weights.length - entry.fst.length) * entry.snd * value) = _
      simp only [computed, Option.getD_some]
      exact ih tailSupport tailSuccess _

def standaloneValidHeaderSomeCheckedStep (weights : List Nat) (child : List Nat → Option Int) : Option Int :=
  match standaloneValidHeaderSomeCheckedRows weights child (standaloneValidHeaderAssemblies weights)
      (standaloneValidHeaderSomeCycle weights) with
  | none => none
  | some total => if 0 ≤ total then some total else none

theorem standalone_valid_header_some_checked_step_count (weights : List Nat)
    (ordered : sortedMassList weights = weights) (size : 2 ≤ weights.length)
    (child : List Nat → Option Int)
    (models : ∀ entry ∈ standaloneValidHeaderAssemblies weights,
      entry.fst.length ≠ weights.length → child entry.fst = some (listHeaderMass entry.fst : Int)) :
    standaloneValidHeaderSomeCheckedStep weights child = some (listHeaderMass weights : Int) := by
  have success : ∀ entry ∈ standaloneValidHeaderAssemblies weights,
      entry.fst.length ≠ weights.length → ∃ value, child entry.fst = some value := by
    intro entry member proper
    exact ⟨_, models entry member proper⟩
  have rows := standalone_valid_header_some_checked_rows_success weights ordered child
    (standaloneValidHeaderAssemblies weights) (fun _ member => member) success
    (standaloneValidHeaderSomeCycle weights)
  have scalar := standalone_valid_header_some_step_count weights size
    (fun word => (child word).getD 0) (by
      intro entry member proper
      rw [models entry member proper, Option.getD_some])
  change standaloneValidHeaderSomeCheckedRows weights child (standaloneValidHeaderAssemblies weights)
    (standaloneValidHeaderSomeCycle weights) = some (standaloneValidHeaderSomeStep weights
      (fun word => (child word).getD 0)) at rows
  rw [scalar] at rows
  rw [standaloneValidHeaderSomeCheckedStep, rows]
  dsimp only
  rw [ite_eq_left (Int.natCast_nonneg _)]

end ReducibleFlow.Formal

