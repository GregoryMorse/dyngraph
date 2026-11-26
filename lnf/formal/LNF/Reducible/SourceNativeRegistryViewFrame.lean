module

public import LNF.Reducible.SourceNativeGCIteratorOwner

public section

/-! Arbitrary owned word views survive SAME native method calls and field
rows from ordinary initial object/table/scratch/iterator range separation.
New current-table separation is derived from the actual allocation geometry;
no final descriptor/frame certificate or readonly callback is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetRegistryViewProtected (scratch : Nat) (registry : NativeSetRegistry V) (view : NativeWordBuffer) : Prop :=
  ∀ object table state, registry.records object = some (table, state) →
    NativeSetClientProtected object table state.array.entries.length scratch view

theorem nativeSetRegistryCall_view_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (request : NativeSetReceiverRequest V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) (positive : 0 < view.words)
    (protectedView : NativeSetRegistryViewProtected scratch registry view) :
    NativeWordOwns result.allocations view ∧ NativeSetRegistryViewProtected scratch (nativeSetRegistryWrite registry object result) view ∧
      ∀ address, NativeWordMember view address → result.heap address = registry.heap address := by
  obtain ⟨table, state, present, receiverCall, geometry, frames⟩ := call
  have regions := protectedView object table state present
  have frame := frames view owned positive regions
  refine ⟨frame.1, ?_, frame.2⟩
  intro peer peerTable peerState peerPresent
  by_cases selected : peer = object
  · subst peer
    rw [nativeSetRegistryWrite_self] at peerPresent
    have same := Option.some.inj peerPresent
    cases same
    exact ⟨regions.1, nativeSetCurrentTableGeometry_disjoint registry.allocations object table state.array.entries.length result geometry view owned regions.1 regions.2.1, regions.2.2⟩
  · rw [nativeSetRegistryWrite_other registry object peer result selected] at peerPresent
    exact protectedView peer peerTable peerState peerPresent

theorem nativeGraphCallStep_view_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) (positive : 0 < view.words)
    (protectedView : NativeSetRegistryViewProtected scratch registry view) :
    NativeWordOwns after.allocations view ∧ NativeSetRegistryViewProtected scratch after view ∧
      ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    exact nativeSetRegistryCall_view_frame dummy objectValue scratch hash registry object request.request call view owned positive protectedView

theorem nativeGraphIteratorRowRun_view_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs)
    (view : NativeWordBuffer) (positive : 0 < view.words) (iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view) :
    NativeWordOwns registry.allocations view → NativeSetRegistryViewProtected scratch registry view →
      NativeWordOwns after.allocations view ∧ NativeSetRegistryViewProtected scratch after view ∧
      ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro owned protectedView
    exact ⟨owned, protectedView, nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan view iteratorSeparate⟩
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro owned protectedView
    have after := nativeGraphCallStep_view_frame dummy objectValue scratch hash step view owned positive protectedView
    exact ⟨after.1, after.2.1, fun address member => (after.2.2 address member).trans
      (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan view iteratorSeparate address member)⟩
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro owned protectedView
    have middle := nativeGraphCallStep_view_frame dummy objectValue scratch hash step view owned positive protectedView
    have after := ih middle.1 middle.2.1
    exact ⟨after.1, after.2.1, fun address member => (after.2.2 address member).trans
      ((middle.2.2 address member).trans (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan view iteratorSeparate address member))⟩

end LNF.Reducible
