module
public import AddressedPopRecord

@[expose] public section


set_option autoImplicit false

/-! The completed and remaining leaf handles are obtained from the
physically rewritten parent record. The program reads no logical fresh
counter. Its choices match the actual allocator results in the event
branch and the retained target in the singleton branch. -/
namespace DynamicLexBFS.AddressedRecordedChildren
open CertificateHeap
variable {α : Type}

structure Choices where
  done : Nat
  cell : Option Nat
  charge : Nat

def choices (heap : Heap α) (target : Nat) (empty : Bool) : Choices :=
  if empty then ⟨target,none,1⟩ else
    match heap target with
    | none => ⟨0,none,2⟩
    | some node =>
      match node.data with
      | .branch _ _ left right => ⟨left,some right,3⟩
      | .cell _ | .done _ _ => ⟨0,none,3⟩

theorem fork_choices (pool : SparseIntervalPool.State) (heap : Heap α) (target : Nat)
    (old : Node α) (hr : heap target=some old) (kind : History.Kind α) (time : Nat)
    (left right : CertificateRecord.Child α) :
    choices (AddressedForkProgram.fork pool heap target kind time left right).1.2 target false=
      ⟨(SparseIntervalPool.allocate pool).handle,
        some (SparseIntervalPool.allocate (SparseIntervalPool.allocate pool).state).handle,3⟩ := by
  have ht : (AddressedForkProgram.fork pool heap target kind time left right).1.2 target=
      some ⟨old.parent,old.born,.branch kind time (SparseIntervalPool.allocate pool).handle
        (SparseIntervalPool.allocate (SparseIntervalPool.allocate pool).state).handle⟩ := by
    simp only [AddressedForkProgram.fork,hr,CertificateHeap.write,ite_eq_left]
  simp only [choices,ht,Bool.false_eq_true,ite_false]

theorem record_choices (pool : SparseIntervalPool.State) (heap : Heap α) (target source : Nat)
    (old : Node α) (hr : heap target=some old) (vertex : α) (time : Nat) (empty : Bool) :
    choices (AddressedPopRecord.record pool heap target source vertex time empty).1.2 target empty=
      if empty then ⟨target,none,1⟩ else
        ⟨(SparseIntervalPool.allocate pool).handle,
          some (SparseIntervalPool.allocate (SparseIntervalPool.allocate pool).state).handle,3⟩ := by
  cases empty with
  | true => rfl
  | false => exact fork_choices pool heap target old hr (.pop vertex) time (.done vertex time) (.cell source)

theorem selected_charge (heap : Heap α) (target : Nat) (empty : Bool) :
    (choices heap target empty).charge≤3 := by
  cases empty with
  | true =>
    change 1≤3
    omega
  | false =>
    cases hr : heap target with
    | none => simp [choices,hr]
    | some node => cases hd : node.data <;> simp [choices,hr,hd]

end DynamicLexBFS.AddressedRecordedChildren
