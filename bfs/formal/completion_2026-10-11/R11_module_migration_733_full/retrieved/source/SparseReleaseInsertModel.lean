module
public import SparseReleaseInsertGeometry
public import SparseInsertLinks
public import SparseLiveRanges

@[expose] public section


set_option autoImplicit false

/-! The absence conditions for singleton insertion are derived from the
actual endpoint and start-index reads. They are not output contracts. -/
namespace DynamicLexBFS.SparseReleaseInsertModel
open SparseIntervalPool SparseIntervalModel

def released (state : State) (handle : Nat) : State :=
  let inserted := insertRange state handle
  {inserted.1 with live:=set inserted.1.live handle false}

theorem model (state : State) (pre post starts : List Nat) (handle : Nat)
    (hm : Model state (pre++handle::post) starts)
    (hl : state.ends (handle-1)=none) (hr : state.ranges (handle+1)=none) :
    Model (released state handle) (pre++post) (handle::starts) := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hleft : ∀ start∈starts, ∀ high, SparseIntervalViews.uppers state start=some high → high+1≠handle := by
    intro start hs high hu he
    obtain ⟨range,hlookup,hupper⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hu
    have hendpoint : range.upper=handle-1 := by omega
    have hsome := (hm.endpoints (handle-1) start).mpr ⟨range,hs,hlookup,hendpoint⟩
    rw [hl] at hsome
    cases hsome
  have hright : handle+1∉starts := by
    intro hs
    obtain ⟨range,hlookup,_,_,_⟩ := hm.partition.rangeBounds (handle+1) hs
    rw [hr] at hlookup
    cases hlookup
  have hgeo := SparseReleaseInsertGeometry.release state.capacity state.live
    (SparseIntervalViews.uppers state) pre post starts handle
    (SparseGeometry.project _ _ _ hm.partition) hleft hright
  have hnot := SparseLiveRanges.not_start state _ starts hm handle hlive
  have hb := hm.partition.liveBounds handle (by simp)
  have houtside : handle∉0::starts := by
    intro h
    rcases List.mem_cons.mp h with he | hs
    · omega
    · exact hnot hs
  have hv := SparseIntervalViews.insert_view state handle
  refine ⟨?_,SparseInsertLinks.links state _ starts handle hm houtside,
    SparseLiveRanges.insert_endpoints state _ starts hm handle hlive⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (insertRange state handle).1.capacity
    (set (insertRange state handle).1.live handle false)
    (SparseIntervalViews.uppers (insertRange state handle).1) (pre++post) (handle::starts)
  rw [hv.1,hv.2.1,hv.2.2]
  exact hgeo

theorem release (state : State) (pre post starts : List Nat) (handle : Nat)
    (hm : Model state (pre++handle::post) starts)
    (hl : state.ends (handle-1)=none) (hr : state.ranges (handle+1)=none) :
    Model (SparseIntervalPool.release state handle).1 (pre++post) (handle::starts) := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hs : (SparseIntervalPool.release state handle).1=released state handle := by
    simp only [SparseIntervalPool.release,hlive,ite_true,hl,hr,released]
  rw [hs]
  exact model state pre post starts handle hm hl hr

end DynamicLexBFS.SparseReleaseInsertModel
