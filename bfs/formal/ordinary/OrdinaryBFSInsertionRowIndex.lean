module
public import OrdinaryBFSInsertionQueues
public import OrdinaryBFSIndexedCandidateRows

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25 and BFS:revised:accounting. Use the same linked rows
and pair-membership dictionary for insertion. A separate present bit
preserves the difference between an absent and a monitored empty row. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionRowIndex
open OrdinaryBFSInsertionQueues OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionCandidateTable
variable {α : Type} [DecidableEq α]

structure Layer (α : Type) where
  table : Index α
  present : α → Bool

structure Matches (s : Layer α) (rows : α → Option (List α)) : Prop where
  linked : Represents s.table (bucket rows)
  present : ∀ p, s.present p = (rows p).isSome

omit [DecidableEq α] in
def empty : Layer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false⟩

omit [DecidableEq α] in
theorem empty_matches : Matches (empty : Layer α) (fun _ => none) := by
  exact ⟨empty_represents,fun _ => rfl⟩

def ensure (s : Layer α) (owner : α) : Layer α := {s with present := mark s.present owner}

theorem ensure_matches (s : Layer α) (rows : α → Option (List α)) (owner : α) (before : Matches s rows) :
    Matches (ensure s owner) (setRow rows owner (bucket rows owner)) := by
  have kept : bucket (setRow rows owner (bucket rows owner)) = bucket rows := by
    funext p
    by_cases same : p = owner
    · subst p
      simp [setRow,bucket]
    · simp [setRow,bucket,same]
  refine ⟨by simpa [ensure,kept] using before.linked,?_⟩
  intro p
  by_cases same : p = owner
  · simp [ensure,mark,setRow,same]
  · simp [ensure,mark,setRow,same,before.present]

def append (s : Layer α) (owner v : α) : Layer α × Nat :=
  let pushed := add s.table owner v
  (⟨pushed.1,mark s.present owner⟩,pushed.2+1)

theorem append_matches (s : Layer α) (rows : α → Option (List α)) (owner v : α)
    (before : Matches s rows) (fresh : v ∉ bucket rows owner) :
    Matches (append s owner v).1 (setRow rows owner (bucket rows owner ++ [v])) ∧
      (append s owner v).2 = 10 := by
  have absent : s.table.seen (owner,v) = false :=
    Bool.eq_false_iff.mpr (fun found => fresh ((before.linked.membership owner v).1 found))
  have rowValues : addCandidate (bucket rows) owner v = bucket (setRow rows owner (bucket rows owner ++ [v])) := by
    funext p
    by_cases same : p = owner
    · subst p
      have absentFromRow : v ∉ (rows owner).getD [] := fresh
      simp [addCandidate,setRow,bucket,absentFromRow]
    · simp [addCandidate,setRow,bucket,same]
  obtain ⟨linked,charged⟩ := add_correct_cost s.table (bucket rows) owner v before.linked
  refine ⟨⟨by simpa [append,rowValues] using linked,?_⟩,?_⟩
  · intro p
    by_cases same : p = owner
    · simp [append,mark,setRow,same]
    · simp [append,mark,setRow,same,before.present]
  · simp [append,charged,absent]

omit [DecidableEq α] in
theorem membership_lookup (s : Layer α) (rows : α → Option (List α)) (owner v : α) (model : Matches s rows) :
    s.table.seen (owner,v) = true ↔ v ∈ bucket rows owner :=
  model.linked.membership owner v

theorem row_lookup (s : Layer α) (rows : α → Option (List α)) (owner : α) (model : Matches s rows) :
    OrdinaryBFSIndexedCandidateRows.read s.table owner =
      some (bucket rows owner,(bucket rows owner).length+2) :=
  read_correct_cost s.table (bucket rows) owner model.linked

end DynamicLexBFS.OrdinaryBFSInsertionRowIndex
