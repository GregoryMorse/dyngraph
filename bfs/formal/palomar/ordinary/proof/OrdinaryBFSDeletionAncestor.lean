module
public import OrdinaryBFSDeletionTraversal

@[expose] public section

set_option autoImplicit false

/-! BFS:27. Execute the old-tree ancestry test by following parent pointers.
The counter records one unit for each parent pointer read. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionAncestor
open OrdinaryBFSState OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal
variable {α : Type} [DecidableEq α]

def ancestor (parent : α → Option α) (top : α) : Nat → α → Bool × Nat
  | 0, v => (decide (v = top),0)
  | n+1, v =>
    if v = top then (true,0) else
      match parent v with
      | none => (false,1)
      | some p =>
        let rest := ancestor parent top n p
        (rest.1,rest.2+1)

theorem ancestor_sound (parent : α → Option α) (top : α) (n : Nat) (v : α)
    (yes : (ancestor parent top n v).1 = true) : Below parent top v := by
  induction n generalizing v with
  | zero =>
    have eq : v = top := by simpa [ancestor] using yes
    subst v
    exact .start
  | succ n ih =>
    by_cases same : v = top
    · subst v
      exact .start
    · cases edge : parent v with
      | none => simp [ancestor,same,edge] at yes
      | some p =>
        have earlier : (ancestor parent top n p).1 = true := by simpa [ancestor,same,edge] using yes
        exact .child (ih p earlier) edge

theorem ancestor_reads (parent : α → Option α) (top : α) (n : Nat) (v : α) :
    (ancestor parent top n v).2 ≤ n := by
  induction n generalizing v with
  | zero => simp [ancestor]
  | succ n ih =>
    by_cases same : v = top
    · simp [ancestor,same]
    · cases edge : parent v with
      | none => simp [ancestor,same,edge]
      | some p => simpa [ancestor,same,edge] using Nat.succ_le_succ (ih p)

theorem ancestor_complete (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (top v : α) (inside : Below old.parent top v)
    (n : Nat) (enough : old.order.idxOf v ≤ n) :
    (ancestor old.parent top n v).1 = true := by
  induction inside generalizing n with
  | start => cases n <;> simp [ancestor]
  | @child p v entered edge ih =>
    by_cases same : v = top
    · cases n <;> simp [ancestor,same]
    · have mem := parent_member E r old valid p v edge
      have notRoot : v ≠ r := by
        intro eq
        rw [eq,valid.view.root_parent] at edge
        cases edge
      have strict := (earlier_parent E r old valid v p mem notRoot edge).2
      cases n with
      | zero => omega
      | succ n =>
        have rest := ih n (by omega)
        simp [ancestor,same,edge,rest]

theorem ancestor_exact (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (top v : α) :
    (ancestor old.parent top old.order.length v).1 = true ↔ Below old.parent top v := by
  constructor
  · exact ancestor_sound old.parent top _ v
  · intro inside
    exact ancestor_complete E r old valid top v inside _ (List.idxOf_le_length (l := old.order))

end DynamicLexBFS.OrdinaryBFSDeletionAncestor
