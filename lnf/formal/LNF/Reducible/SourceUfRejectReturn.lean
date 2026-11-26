module

public import LNF.Reducible.SourceUfSnapshotObservations

@[expose] public section

/-! Literal prepared reject() tail after normal restoration: native integer
    counter increment, then False return or ValueError("Irreducible"). These
    are logical completion tags, not physical exception allocation semantics.
    This does not assume the helper preserved the original counter value. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive UfRejectCompletion where
  | returnedFalse | raisedIrreducible
  deriving DecidableEq

inductive SourceUfRejectReturnRun (self : Nat) (irreducibleIsError : Bool)
    (before : OwnedHeap) : OwnedHeap → UfRejectCompletion → Prop where
  | finish {after : OwnedHeap} {count : Int}
      (read : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
      (increment : ownedTreeAttributeAssign before self "rejected_ops" (.integer (count + 1)) = some after) :
      SourceUfRejectReturnRun self irreducibleIsError before after
        (if irreducibleIsError then .raisedIrreducible else .returnedFalse)

theorem sourceUfRejectReturn_counterAndCompletion {before after : OwnedHeap} {self : Nat}
    {error : Bool} {completion : UfRejectCompletion}
    (run : SourceUfRejectReturnRun self error before after completion) :
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    ∃ count : Int, readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count) ∧
      readAttribute after.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) := by
  cases run with
  | finish read increment =>
    exact ⟨rfl,_,read,by simpa using ufAttributeAssign_read increment "rejected_ops"⟩

theorem sourceUfRejectReturn_frames {before after : OwnedHeap} {self : Nat}
    {error : Bool} {completion : UfRejectCompletion}
    (run : SourceUfRejectReturnRun self error before after completion) :
    after.owners = before.owners ∧
    (∀ address, address ≠ self → after.heap address = before.heap address) ∧
    (∀ address name, name ≠ "rejected_ops" →
      readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name) ∧
    (∀ receiver key, readSubscript after.heap receiver key = readSubscript before.heap receiver key) ∧
    (∀ address, nativeSetMembers after.heap address = nativeSetMembers before.heap address) := by
  cases run with
  | finish read increment =>
    rename_i count
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType read
    have actual := ownedTreeAttributeAssign_heapRun increment
    have afterTyped : after.heap self = some (.attributes
        (fun current => if current = "rejected_ops" then some (.integer (count + 1)) else attrs current)
        (if attrs "rejected_ops" = none then order ++ ["rejected_ops"] else order)) := by
      rw [treeAttributeAssign_result typed actual]
      simp [replaceObject]
    refine ⟨ownedTreeAttributeAssign_owners increment,?_,?_,?_,?_⟩
    · intro address different
      exact ufAttributeAssign_other different increment
    · intro address name different
      exact ufAttributeAssign_namedFieldFrame different increment
    · intro receiver key
      cases receiver <;> cases key <;> try rfl
      rename_i address index
      by_cases same : address = self
      · subst address; simp [readSubscript,typed,afterTyped]
      · simp only [readSubscript,ufAttributeAssign_other same increment]
    · intro address
      funext candidate
      by_cases same : address = self
      · subst address; simp [nativeSetMembers,nativeIntSetContains,typed,afterTyped]
      · simp only [nativeSetMembers,nativeIntSetContains,ufAttributeAssign_other same increment]

theorem sourceUfRejectReturn_nonAttributeObject {before after : OwnedHeap} {self address : Nat}
    {error : Bool} {completion : UfRejectCompletion} {object : Object}
    (typed : before.heap address = some object)
    (notAttributes : ∀ attrs order, object ≠ .attributes attrs order)
    (run : SourceUfRejectReturnRun self error before after completion) :
    after.heap address = before.heap address := by
  have separate : address ≠ self := by
    intro same; subst address
    cases run with
    | finish read increment =>
      obtain ⟨attrs,order,actual⟩ := ufReadAttribute_beforeType read
      exact notAttributes attrs order (Option.some.inj (typed.symm.trans actual))
  exact (sourceUfRejectReturn_frames run).2.1 address separate

theorem sourceUfRejectReturn_auxiliary {before after : OwnedHeap} {self tree : Nat}
    {error : Bool} {completion : UfRejectCompletion} {data : DfsSnapshotPayload}
    (observed : UfDfsAuxiliaryRestored before.heap tree data)
    (run : SourceUfRejectReturnRun self error before after completion) :
    UfDfsAuxiliaryRestored after.heap tree data := by
  have fields := (sourceUfRejectReturn_frames run).2.2.1
  refine ⟨?_,?_,?_⟩
  · obtain ⟨address,field,typed⟩ := observed.parents
    refine ⟨address,(fields tree "pred" (by decide)).trans field,?_⟩
    exact (sourceUfRejectReturn_nonAttributeObject typed (by intros; intro h; cases h) run).trans typed
  · obtain ⟨address,field,typed⟩ := observed.roots
    refine ⟨address,(fields tree "root_succ" (by decide)).trans field,?_⟩
    exact (sourceUfRejectReturn_nonAttributeObject typed (by intros; intro h; cases h) run).trans typed
  · intro entries order level
    obtain ⟨address,field,typed⟩ := observed.level entries order level
    refine ⟨address,(fields tree "level" (by decide)).trans field,?_⟩
    exact (sourceUfRejectReturn_nonAttributeObject typed (by intros; intro h; cases h) run).trans typed

end LNF.Reducible.DfsD3
