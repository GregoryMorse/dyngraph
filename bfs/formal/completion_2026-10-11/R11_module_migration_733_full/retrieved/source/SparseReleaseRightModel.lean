module
public import SparseReleaseRightGeometry
public import SparseShiftLinks
public import SparseLiveRanges

@[expose] public section


set_option autoImplicit false

/-! The right-only release branch is an actual indexed address shift,
with absence of a left neighbor derived from the endpoint read. -/
namespace DynamicLexBFS.SparseReleaseRightModel
open SparseIntervalPool SparseIntervalModel

def released (state : State) (handle : Nat) (range : Range) : State :=
  let shifted := shift state (handle+1) handle range
  {shifted.1 with live:=set shifted.1.live handle false}

theorem model (state : State) (pre post before after : List Nat) (handle : Nat) (range : Range)
    (hm : Model state (pre++handle::post) (before++(handle+1)::after))
    (hl : state.ends (handle-1)=none) (hr : state.ranges (handle+1)=some range) :
    Model (released state handle range) (pre++post) (before++handle::after) := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hu : SparseIntervalViews.uppers state (handle+1)=some range.upper :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩
  have hleft : ∀ start∈before++(handle+1)::after, ∀ high,
      SparseIntervalViews.uppers state start=some high → high+1≠handle := by
    intro start hs high hupper he
    obtain ⟨node,hlookup,hvalue⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hupper
    have hendpoint : node.upper=handle-1 := by omega
    have hsome := (hm.endpoints (handle-1) start).mpr ⟨node,hs,hlookup,hendpoint⟩
    rw [hl] at hsome
    cases hsome
  have hgeo := SparseReleaseRightGeometry.release state.capacity state.live
    (SparseIntervalViews.uppers state) pre post before after handle range.upper
    (SparseGeometry.project _ _ _ hm.partition) hu hleft
  have hnot := SparseLiveRanges.not_start state _ _ hm handle hlive
  have hrest : handle∉before++after := by
    intro h
    exact hnot ((SparseListRemove.member before after (handle+1) handle hm.partition.startsNodup).mp h).1
  have hb := hm.partition.liveBounds handle (by simp)
  have houtside : handle∉0::(before++after) := by
    intro h
    rcases List.mem_cons.mp h with he | hs
    · omega
    · exact hrest hs
  have hv := SparseIntervalViews.shift_view state (handle+1) handle range
  refine ⟨?_,SparseShiftLinks.links state _ before after (handle+1) handle range hm hr houtside,
    SparseEndpointInsert.shift_endpoints state _ before after (handle+1) handle range hm hr hrest⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (shift state (handle+1) handle range).1.capacity
    (set (shift state (handle+1) handle range).1.live handle false)
    (SparseIntervalViews.uppers (shift state (handle+1) handle range).1) (pre++post) (before++handle::after)
  rw [hv.1,hv.2.1,hv.2.2]
  exact hgeo

theorem release (state : State) (pre post before after : List Nat) (handle : Nat) (range : Range)
    (hm : Model state (pre++handle::post) (before++(handle+1)::after))
    (hl : state.ends (handle-1)=none) (hr : state.ranges (handle+1)=some range) :
    Model (SparseIntervalPool.release state handle).1 (pre++post) (before++handle::after) := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hout : (SparseIntervalPool.release state handle).1=released state handle range := by
    simp only [SparseIntervalPool.release,hlive,ite_true,hl,hr,released]
  rw [hout]
  exact model state pre post before after handle range hm hl hr

end DynamicLexBFS.SparseReleaseRightModel
