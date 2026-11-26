module
public import PaperRawHistorySchedule

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Necessary numeric dependency of RAW_HISTORY_TARGETS.json. Actual
returned record-growth bounds propagate a length envelope. This is not
a simultaneous storage theorem or an assumed operation multiplicity. -/
namespace DynamicLexBFS.PaperRawHistoryBounds
open PaperRawHistoryModel PaperGrowingStored

theorem domains (width bits : Nat) (action : Action Nat) (V order : List Nat) (source : State Nat)
    (data : Witness) (foot : Footprint) (room : EntryRoom width bits action V order source foot) (below : Below data foot) :
    PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position := by
  refine ⟨room.width_room,room.bits_room,room.universe_room,room.action_labels,room.outgoing_room,room.incoming_room,
    room.level_room,room.time_room,room.node_room,room.slot_room,room.registered_room,room.child_room,room.root_room,?_,?_,?_⟩
  · intro bank
    have h:=room.bank_room bank;have g:=below.1 bank;omega
  · exact ⟨by have h:=room.children_room;have g:=below.2.1;omega,
      by have h:=room.roots_room;have g:=below.2.2.1;omega,
      by have h:=room.scalar_room;have g:=below.2.2.2.1;omega⟩
  · have h:=room.position_room;have g:=below.2.2.2.2;omega

theorem post_below (before after : Witness) (foot : Footprint) (B : Nat) (below : Below before foot)
    (banks : ∀ bank,(after.records bank).length≤(before.records bank).length+131072*B+512)
    (positions : after.position.length≤before.position.length+2*B)
    (tree : PaperTreeCallGrowth.Growth before.tree after.tree (256*B)) : Below after (advance foot B) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro bank
    have h:=banks bank;have g:=below.1 bank
    change (after.records bank).length≤foot.banks bank+131072*B+512
    omega
  · have h:=tree.children;have g:=below.2.1
    change after.tree.children.length≤foot.children+256*B
    omega
  · have h:=tree.roots;have g:=below.2.2.1
    change after.tree.roots.length≤foot.roots+256*B
    omega
  · have h:=tree.scalar;have g:=below.2.2.2.1
    change after.tree.scalar.length≤foot.scalar+256*B
    omega
  · have g:=below.2.2.2.2
    change after.position.length≤foot.positions+2*B
    omega

theorem step_positive (action : Action Nat) (E : Nat → Nat → Bool) (V order : List Nat) (source : State Nat) :
    1≤stepBudget action E V order source := by
  cases action with
  | register v => exact Nat.le_refl _
  | arc ins x y =>
    change 1≤1+PaperEntryProgram.budget ins E x y (PaperEndpointRegistration.preparedVertices ins V x y) order
      (PaperEndpointRegistration.prepare ins source.bfs x y).1.base.base.base.core.globalOrder.position
      (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins source.graph x y).value.outgoing)
      (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins source.graph x y).value.incoming)
    omega

end DynamicLexBFS.PaperRawHistoryBounds
