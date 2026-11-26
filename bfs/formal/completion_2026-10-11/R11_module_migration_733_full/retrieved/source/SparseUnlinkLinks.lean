module
public import SparseRangeLinks
public import SparseUnlinkFields
public import SparseLiftFrames

@[expose] public section


set_option autoImplicit false

/-! Actual pool unlinking is the checked circular unlink followed by
clearing the removed record. Its sentinel tail is derived locally. -/
namespace DynamicLexBFS.SparseUnlinkLinks
open SparseIntervalPool SparseIntervalModel

theorem heap (state : State) (live pre post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (pre++key::post)) (hr : state.ranges key=some range) :
    lift (unlink state key range).1 (IndexedLinks.last 0 (pre++post))=
      SparseIndexedFrames.clear
        (IndexedLinks.unlinkState (lift state (IndexedLinks.last 0 (pre++key::post))) key) key := by
  have hk : key∈pre++key::post := by simp
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds key hk
  have hz : key≠0 := by omega
  have hn : SparseLinkViews.next state key=range.following := by
    simp only [SparseLinkViews.next,SparseLinkViews.field,hr,Option.map_some,Option.getD_some]
  have hpv : SparseLinkViews.previous state key=range.previous := by
    simp only [SparseLinkViews.previous,SparseLinkViews.field,hr,Option.map_some,Option.getD_some]
  have hb := SparseRangeLinks.neighbors state live _ hm key range hk hr
  have hf := SparseUnlinkFields.fields state key range hb.1 hb.2
  have ht := SparseIndexedFrames.tail_after_remove
    (lift state (IndexedLinks.last 0 (pre++key::post))) key pre post hm.links
  simp only [lift,ite_eq_right hz,hr,Option.map_some,Option.getD_some] at ht
  rw [SparseLiftFrames.lift_frame,SparseUnlinkFields.head,ht,hf.1,hf.2,
    SparseLiftFrames.lift_frame]
  exact SparseLiftFrames.unlink_frame state.first (IndexedLinks.last 0 (pre++key::post))
    key range.previous range.following (SparseLinkViews.next state) (SparseLinkViews.previous state)
    hz hn hpv

theorem links (state : State) (live pre post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (pre++key::post)) (hr : state.ranges key=some range) :
    Links (unlink state key range).1 (pre++post) := by
  change IndexedLinks.Rep (lift (unlink state key range).1 (IndexedLinks.last 0 (pre++post))) 0 _
  rw [heap state live pre post key range hm hr]
  exact SparseIndexedFrames.unlink_clear_rep _ key pre post hm.links

end DynamicLexBFS.SparseUnlinkLinks
