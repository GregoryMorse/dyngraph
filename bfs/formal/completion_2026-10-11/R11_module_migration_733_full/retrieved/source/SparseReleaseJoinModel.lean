module
public import SparseReleaseJoinGeometry
public import SparseUnlinkLinks
public import SparseExtendLinks
public import SparseExtendEndpoints

@[expose] public section


set_option autoImplicit false

/-! The actual join first unlinks the right record, then extends the
updated left record. Only link and endpoint invariants are used between
those operations; the full partition is restored at the branch boundary. -/
namespace DynamicLexBFS.SparseReleaseJoinModel
open SparseIntervalPool SparseIntervalModel

def released (state : State) (handle start : Nat) (right : Range) : State :=
  let removed := unlink state (handle+1) right
  let expanded := extend removed.1 start right.upper
  {expanded.1 with live:=set expanded.1.live handle false}

theorem model (state : State) (pre post before after : List Nat) (handle start : Nat) (right : Range)
    (hm : Model state (pre++handle::post) (before++(handle+1)::after))
    (hl : state.ends (handle-1)=some start) (hr : state.ranges (handle+1)=some right) :
    Model (released state handle start right) (pre++post) (before++after) := by
  obtain ⟨left,hs,hleftLookup,hleftUpper⟩ := (hm.endpoints (handle-1) start).mp hl
  have huLeft : SparseIntervalViews.uppers state start=some (handle-1) :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨left,hleftLookup,hleftUpper⟩
  have huRight : SparseIntervalViews.uppers state (handle+1)=some right.upper :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨right,hr,rfl⟩
  have hproject := SparseGeometry.project _ _ _ hm.partition
  have hgeo := SparseReleaseJoinGeometry.release state.capacity state.live
    (SparseIntervalViews.uppers state) pre post before after handle start right.upper hproject hs huLeft huRight
  obtain ⟨oldHigh,hupper,_,hspan,_⟩ := hproject.rangeBounds start hs
  have hhigh : oldHigh=handle-1 := Option.some.inj (hupper.symm.trans huLeft)
  have hdistinct : start≠handle+1 := by omega
  have hsurvive := (SparseListRemove.member before after (handle+1) start hm.partition.startsNodup).mpr
    ⟨hs,hdistinct⟩
  let cut := (unlink state (handle+1) right).1
  have hcutView := SparseIntervalViews.unlink_view state (handle+1) right
  have hcutUpper : SparseIntervalViews.uppers cut start=some (handle-1) := by
    change SparseIntervalViews.uppers (unlink state (handle+1) right).1 start=some (handle-1)
    rw [hcutView.2.2,set_other _ _ _ _ hdistinct]
    exact huLeft
  obtain ⟨updatedLeft,hupdatedLookup,hupdatedUpper⟩ :=
    (SparseEndpointIndex.upper_lookup cut start (handle-1)).mp hcutUpper
  have hcutLinks : Links cut (before++after) := SparseUnlinkLinks.links state _ before after (handle+1) right hm hr
  have hcutEnds : Endpoints cut (before++after) :=
    SparseEndpointIndex.unlink_endpoints state _ before after (handle+1) right hm hr
  have hnewEndpoint : cut.ends right.upper=none := by
    change (unlink state (handle+1) right).1.ends right.upper=none
    rw [SparseEndpointViews.unlink_endpoints,set_same]
  have hends : Endpoints (extend cut start right.upper).1 (before++after) := by
    apply (SparseEndpointIndex.endpoints_view _ _).mpr
    obtain ⟨leftPre,leftPost,horder⟩ := IndexedSplit.member_split start (before++after) hsurvive
    have hrep : SparseEndpointIndex.Rep cut.ends (SparseIntervalViews.uppers cut) (leftPre++start::leftPost) := by
      rw [←horder]
      exact (SparseEndpointIndex.endpoints_view _ _).mp hcutEnds
    have hn : (leftPre++start::leftPost).Nodup := by
      rw [←horder]
      exact SparseListRemove.nodup before after (handle+1) hm.partition.startsNodup
    have hout := SparseExtendEndpoints.update cut.ends (SparseIntervalViews.uppers cut)
      leftPre leftPost start (handle-1) right.upper hrep
      (SparseListRemove.missing leftPre leftPost start hn) hcutUpper hnewEndpoint
    rw [←horder] at hout
    change SparseEndpointIndex.Rep (extend cut start right.upper).1.ends
      (SparseIntervalViews.uppers (extend cut start right.upper).1) _
    rw [SparseEndpointViews.extend_endpoints,hupdatedLookup]
    change SparseEndpointIndex.Rep
      (set (set cut.ends updatedLeft.upper none) right.upper (some start))
      (SparseIntervalViews.uppers (extend cut start right.upper).1) _
    rw [hupdatedUpper]
    rw [(SparseIntervalViews.extend_view cut start right.upper).2.2,hupdatedLookup]
    exact hout
  have hextendView := SparseIntervalViews.extend_view cut start right.upper
  refine ⟨?_,SparseExtendLinks.links cut start right.upper (before++after) hcutLinks,hends⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (extend cut start right.upper).1.capacity
    (set (extend cut start right.upper).1.live handle false)
    (SparseIntervalViews.uppers (extend cut start right.upper).1) (pre++post) (before++after)
  rw [hextendView.1,hextendView.2.1,hextendView.2.2,hupdatedLookup]
  rw [hcutView.1,hcutView.2.1,hcutView.2.2]
  exact hgeo

theorem release (state : State) (pre post before after : List Nat) (handle start : Nat) (right : Range)
    (hm : Model state (pre++handle::post) (before++(handle+1)::after))
    (hl : state.ends (handle-1)=some start) (hr : state.ranges (handle+1)=some right) :
    Model (SparseIntervalPool.release state handle).1 (pre++post) (before++after) := by
  have hlive := (hm.partition.liveFields handle).mpr (by simp)
  have hout : (SparseIntervalPool.release state handle).1=released state handle start right := by
    simp only [SparseIntervalPool.release,hlive,ite_true,hl,hr,released]
  rw [hout]
  exact model state pre post before after handle start right hm hl hr

end DynamicLexBFS.SparseReleaseJoinModel
