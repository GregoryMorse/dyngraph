module
public import OrdinaryBFSIndexedInitializationSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:08 and BFS:14. The actual FIFO stores at most one child slot per
discovery. Count its resident order, positions, level endpoints, vertex
fields and held adjacency row together through each scanned entry. -/
namespace DynamicLexBFS.OrdinaryBFSFifoRecords
open OrdinaryBFSState OrdinaryBFSQueue OrdinaryBFSIndexedInitializationSpace
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
def childSlots (vertices : List α) (s : State α) : Nat :=
  (vertices.map (fun p => (s.children p).length)).sum

theorem other_child_slots (vertices : List α) (s : State α) (p v : α) (depth : Nat)
    (outside : p ∉ vertices) : childSlots vertices (push s p v depth) = childSlots vertices s := by
  induction vertices with
  | nil => rfl
  | cons u rest ih =>
    have different : u ≠ p := fun eq => outside (List.mem_cons.mpr (.inl eq.symm))
    have remaining : p ∉ rest := fun present => outside (List.mem_cons_of_mem _ present)
    simp only [childSlots,List.map_cons,List.sum_cons,show (push s p v depth).children u = s.children u by
      simp [push,different], show (rest.map (fun u => ((push s p v depth).children u).length)).sum =
        (rest.map (fun u => (s.children u).length)).sum from ih remaining]

theorem push_child_slots (vertices : List α) (unique : vertices.Nodup) (s : State α) (p v : α) (depth : Nat) :
    childSlots vertices (push s p v depth) ≤ childSlots vertices s+1 := by
  induction vertices with
  | nil => simp [childSlots]
  | cons u rest ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp unique
    change ((push s p v depth).children u).length+childSlots rest (push s p v depth) ≤
      (s.children u).length+childSlots rest s+1
    by_cases same : u = p
    · subst u
      rw [other_child_slots rest s p v depth outside]
      simp [push,Nat.add_right_comm]
    · have head : (push s p v depth).children u = s.children u := by simp [push,same]
      rw [head]
      have passed := ih tail
      omega

def FifoRecords (vertices : List α) (s : State α) (buffer : Nat) : Prop :=
  let n := vertices.length
  FifoFits n s ∧ 4*s.order.length+childSlots vertices s+3*n+buffer+1 ≤ 9*n+1

omit [DecidableEq α] in
theorem fifo_record_bound (vertices : List α) (s : State α) (buffer : Nat)
    (state : FifoFits vertices.length s) (child : childSlots vertices s ≤ s.order.length)
    (row : buffer ≤ vertices.length) : FifoRecords vertices s buffer := by
  have size := state.1
  exact ⟨state,by omega⟩

inductive RowRecords (vertices : List α) (buffer : Nat) (owner : α) (depth : Nat) : List α → State α → Prop where
  | stop {s} (atEnd : FifoRecords vertices s buffer) : RowRecords vertices buffer owner depth [] s
  | scan {v rest s} (atEntry : FifoRecords vertices s buffer)
      (tail : RowRecords vertices buffer owner depth rest (if (s.index v).isSome then s else push s owner v depth)) :
      RowRecords vertices buffer owner depth (v::rest) s

theorem row_records (vertices : List α) (unique : vertices.Nodup) (owner : α) (depth buffer : Nat)
    (row : List α) (s : State α) (trace : RowStates owner depth vertices.length row s)
    (length : buffer ≤ vertices.length) (child : childSlots vertices s ≤ s.order.length) :
    RowRecords vertices buffer owner depth row s ∧
      childSlots vertices (scan owner depth row s) ≤ (scan owner depth row s).order.length := by
  induction trace with
  | stop fit => exact ⟨.stop (fifo_record_bound vertices _ buffer fit child length),child⟩
  | @next v rest s fit _ ih =>
    let after := if (s.index v).isSome then s else push s owner v depth
    have next : childSlots vertices after ≤ after.order.length := by
      dsimp [after]
      split
      · exact child
      · have slots := push_child_slots vertices unique s owner v depth
        have count : (push s owner v depth).order.length = s.order.length+1 := by simp [push]
        rw [count]
        omega
    have observed := ih next
    exact ⟨.scan (fifo_record_bound vertices s buffer fit child length) observed.1,observed.2⟩

inductive FifoRecordTrace (vertices : List α) (succ : α → List α) : Nat → Nat → State α → Prop where
  | zero {i s} (fit : FifoRecords vertices s 0) : FifoRecordTrace vertices succ 0 i s
  | stop {fuel i s} (fit : FifoRecords vertices s 0) (done : s.order[i]? = none) : FifoRecordTrace vertices succ (fuel+1) i s
  | read {fuel i s u} (selected : s.order[i]? = some u)
      (row : RowRecords vertices (succ u).length u (s.level u+1) (succ u) s)
      (tail : FifoRecordTrace vertices succ fuel (i+1) (scan u (s.level u+1) (succ u) s)) :
      FifoRecordTrace vertices succ (fuel+1) i s

theorem fifo_records (vertices : List α) (unique : vertices.Nodup) (succ : α → List α) (fuel i : Nat) (s : State α)
    (trace : FifoStates succ vertices.length fuel i s) (child : childSlots vertices s ≤ s.order.length) :
    FifoRecordTrace vertices succ fuel i s := by
  induction trace with
  | zero fit => exact .zero (fifo_record_bound vertices _ 0 fit child (Nat.zero_le _))
  | stop fit done => exact .stop (fifo_record_bound vertices _ 0 fit child (Nat.zero_le _)) done
  | visit selected bound row _ ih =>
    obtain ⟨records,after⟩ := row_records vertices unique _ _ _ _ _ row bound child
    exact .read selected records (ih after)

theorem seed_child_slots (r : α) (vertices : List α) : childSlots vertices (seed r) = 0 := by
  induction vertices with
  | nil => rfl
  | cons u rest ih =>
    change 0+childSlots rest (seed r) = 0
    simp [ih]

end DynamicLexBFS.OrdinaryBFSFifoRecords
