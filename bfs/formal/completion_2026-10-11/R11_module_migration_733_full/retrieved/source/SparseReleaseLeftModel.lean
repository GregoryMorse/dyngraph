module
public import SparseReleaseLeftGeometry
public import SparseExtendLinks
public import SparseExtendEndpoints
public import SparseLiveRanges

@[expose] public section


set_option autoImplicit false

/-! The actual left-only release branch extends its indexed neighbor.
Both its geometry and its updated endpoint index are composed here. -/
namespace DynamicLexBFS.SparseReleaseLeftModel
open SparseIntervalPool SparseIntervalModel

def released (state : State) (handle start : Nat) : State :=
  let extended := extend state start handle
  {extended.1 with live:=set extended.1.live handle false}

theorem model (state : State) (pre post starts : List Nat) (handle start : Nat)
    (hm : Model state (pre++handle::post) starts)
    (hl : state.ends (handle-1)=some start) (hr : state.ranges (handle+1)=none) :
    Model (released state handle start) (pre++post) starts := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  obtain ⟨range,hs,hlookup,hu⟩ := (hm.endpoints (handle-1) start).mp hl
  have hupper : SparseIntervalViews.uppers state start=some (handle-1) :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hlookup,hu⟩
  have hright : handle+1∉starts := by
    intro hmem
    obtain ⟨node,hread,_,_,_⟩ := hm.partition.rangeBounds (handle+1) hmem
    rw [hr] at hread
    cases hread
  have hgeo := SparseReleaseLeftGeometry.release state.capacity state.live
    (SparseIntervalViews.uppers state) pre post starts handle start
    (SparseGeometry.project _ _ _ hm.partition) hs hupper hright
  have hend : Endpoints (extend state start handle).1 starts := by
    obtain ⟨before,after,horder⟩ := IndexedSplit.member_split start starts hs
    have hctx : Model state (pre++handle::post) (before++start::after) := by
      rw [←horder]
      exact hm
    have hchecked := SparseExtendEndpoints.endpoints state (pre++handle::post) before after start handle
      range hctx hlookup (SparseLiveRanges.endpoint_none state _ starts hm handle hlive)
    rw [←horder] at hchecked
    exact hchecked
  have hv := SparseIntervalViews.extend_view state start handle
  refine ⟨?_,SparseExtendLinks.links state start handle starts hm.links,hend⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (extend state start handle).1.capacity
    (set (extend state start handle).1.live handle false)
    (SparseIntervalViews.uppers (extend state start handle).1) (pre++post) starts
  rw [hv.1,hv.2.1,hv.2.2,hlookup]
  exact hgeo

theorem release (state : State) (pre post starts : List Nat) (handle start : Nat)
    (hm : Model state (pre++handle::post) starts)
    (hl : state.ends (handle-1)=some start) (hr : state.ranges (handle+1)=none) :
    Model (SparseIntervalPool.release state handle).1 (pre++post) starts := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hout : (SparseIntervalPool.release state handle).1=released state handle start := by
    simp only [SparseIntervalPool.release,hlive,ite_true,hl,hr,released]
  rw [hout]
  exact model state pre post starts handle start hm hl hr

end DynamicLexBFS.SparseReleaseLeftModel
