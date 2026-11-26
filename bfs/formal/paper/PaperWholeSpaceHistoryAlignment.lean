module
public import PaperWholeSpaceSearchAgreement
public import PaperRawHistoryBounds

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:thm:correct and LEX:thm:complexity. The release-aware entry
preserves the schedule's observable fields and word counters. Transfer
its finite-word margins using the currently represented storage lengths. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open PaperGrowingStored PaperRawHistoryModel

structure Aligned (actual reference : State Nat) : Prop where
  graph : actual.graph=reference.graph
  order : actual.bfs.base.base.base.core.globalOrder=reference.bfs.base.base.base.core.globalOrder
  rank : actual.bfs.base.base.base.rank=reference.bfs.base.base.base.rank
  tree : actual.bfs.base.base.tree=reference.bfs.base.base.tree
  bounds : actual.bfs.base.bounds=reference.bfs.base.bounds
  registered : actual.bfs.base.base.base.core.registered=reference.bfs.base.base.base.core.registered
  tip : actual.bfs.tip=reference.bfs.tip
  search : PaperWholeSpaceStoredFinish.Common actual.bfs.base.base.base.core.machine reference.bfs.base.base.base.core.machine

theorem budget_agrees (action : Action Nat) (V order : List Nat) (actual reference : State Nat)
    (same : Aligned actual reference) :
    PaperRawEntryModel.budget action V order actual=PaperRawEntryModel.budget action V order reference := by
  cases action with
  | register v => rfl
  | arc ins x y => simp [PaperRawEntryModel.budget,same.graph,same.order]

theorem cutoff_agrees (action : Action Nat) (actual reference : State Nat) (same : Aligned actual reference) :
    PaperRawEntryModel.cutoff action actual=PaperRawEntryModel.cutoff action reference := by
  cases action with
  | register v => rfl
  | arc ins x y => simp [PaperRawEntryModel.cutoff,same.order]

theorem transfer_entry_room (width bits : Nat) (action : Action Nat) (V order : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference)
    (data : Witness) (foot : Footprint) (below : Below data foot)
    (referenceRoom : EntryRoom width bits action V order reference foot) :
    PaperRawEntryModel.Domains width bits action V order actual data.records data.tree data.position := by
  have budget := budget_agrees action V order actual reference same
  have cut := cutoff_agrees action actual reference same
  have nodes := congrArg CertificateRecord.State.next same.search.fields.certificate
  have slots := same.search.fields.slot
  apply PaperRawHistoryBounds.domains width bits action V order actual data foot _ below
  refine ⟨referenceRoom.width_room,referenceRoom.bits_room,referenceRoom.universe_room,referenceRoom.action_labels,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same.graph]; exact referenceRoom.outgoing_room
  · rw [same.graph]; exact referenceRoom.incoming_room
  · rw [same.tree]; exact referenceRoom.level_room
  · rw [cut,budget]; exact referenceRoom.time_room
  · rw [nodes,budget]; exact referenceRoom.node_room
  · rw [slots,budget]; exact referenceRoom.slot_room
  · rw [same.registered]; exact referenceRoom.registered_room
  · rw [same.tree,budget]; exact referenceRoom.child_room
  · rw [same.tree,budget]; exact referenceRoom.root_room
  · rw [budget]; exact referenceRoom.bank_room
  · rw [budget]; exact referenceRoom.children_room
  · rw [budget]; exact referenceRoom.roots_room
  · rw [budget]; exact referenceRoom.scalar_room
  · rw [budget]; exact referenceRoom.position_room

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
