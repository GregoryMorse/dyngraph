module
public import SparseShiftFrame
public import SparseShiftFields
public import SparseRangeLinks

@[expose] public section


set_option autoImplicit false

/-! The actual pool address shift preserves the represented list by
composition with the checked unlink/insert field program. -/
namespace DynamicLexBFS.SparseShiftLinks
open SparseIntervalPool SparseIntervalModel

theorem heap (state : State) (live pre post : List Nat) (old fresh : Nat) (range : Range)
    (hm : Model state live (pre++old::post)) (hr : state.ranges old=some range) (hf : fresh≠0) :
    lift (shift state old fresh range).1 (IndexedLinks.last 0 (pre++fresh::post))=
      SparseIndexedShift.shifted (lift state (IndexedLinks.last 0 (pre++old::post))) old fresh := by
  have hk : old∈pre++old::post := by simp
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds old hk
  have hz : old≠0 := by omega
  have hn : SparseLinkViews.next state old=range.following := by
    simp only [SparseLinkViews.next,SparseLinkViews.field,hr,Option.map_some,Option.getD_some]
  have hpv : SparseLinkViews.previous state old=range.previous := by
    simp only [SparseLinkViews.previous,SparseLinkViews.field,hr,Option.map_some,Option.getD_some]
  have hb := SparseRangeLinks.neighbors state live _ hm old range hk hr
  have hfields := SparseShiftFields.fields state old fresh range hb.1 hb.2
  have ht := SparseIndexedShift.tail_replace
    (lift state (IndexedLinks.last 0 (pre++old::post))) old fresh pre post hm.links
  simp only [lift,ite_eq_right hz,hr,Option.map_some,Option.getD_some] at ht
  rw [SparseLiftFrames.lift_frame,SparseShiftFields.head,ht,hfields.1,hfields.2,
    SparseLiftFrames.lift_frame]
  exact SparseShiftFrame.equation state.first (IndexedLinks.last 0 (pre++old::post))
    old fresh range.previous range.following (SparseLinkViews.next state) (SparseLinkViews.previous state)
    hz hf hn hpv

theorem links (state : State) (live pre post : List Nat) (old fresh : Nat) (range : Range)
    (hm : Model state live (pre++old::post)) (hr : state.ranges old=some range)
    (hf : fresh∉0::(pre++post)) : Links (shift state old fresh range).1 (pre++fresh::post) := by
  have hz : fresh≠0 := fun he => hf (List.mem_cons.mpr (Or.inl he))
  change IndexedLinks.Rep (lift (shift state old fresh range).1 (IndexedLinks.last 0 (pre++fresh::post))) 0 _
  rw [heap state live pre post old fresh range hm hr hz]
  exact SparseIndexedShift.shift_rep _ old fresh pre post hm.links hf

end DynamicLexBFS.SparseShiftLinks
