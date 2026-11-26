module
public import SparseSingletonGeometry
public import SparseUnlinkLinks

@[expose] public section


set_option autoImplicit false

/-! Geometric singleton reservation and actual link/index preservation
compose into the complete model of the executed allocation branch. -/
namespace DynamicLexBFS.SparseSingletonModel
open SparseIntervalPool SparseIntervalModel

def reserveSingleton (state : State) (key : Nat) (range : Range) : State :=
  let removed := unlink state key range
  {removed.1 with live:=set removed.1.live key true}

theorem model (state : State) (live pre post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (pre++key::post)) (hr : state.ranges key=some range)
    (hu : range.upper=key) :
    Model (reserveSingleton state key range) (key::live) (pre++post) := by
  have hupper : SparseIntervalViews.uppers state key=some key :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,hu⟩
  have hgeo := SparseSingletonGeometry.reserve state.capacity state.live
    (SparseIntervalViews.uppers state) live pre post key
    (SparseGeometry.project state live _ hm.partition) hupper
  have hv := SparseIntervalViews.unlink_view state key range
  refine ⟨?_,SparseUnlinkLinks.links state live pre post key range hm hr,
    SparseEndpointIndex.unlink_endpoints state live pre post key range hm hr⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (unlink state key range).1.capacity
    (set (unlink state key range).1.live key true)
    (SparseIntervalViews.uppers (unlink state key range).1) (key::live) (pre++post)
  rw [hv.1,hv.2.1,hv.2.2]
  exact hgeo

theorem allocation (state : State) (live post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (key::post)) (hr : state.ranges key=some range) (hu : range.upper=key) :
    Model (allocate state).state (key::live) post := by
  have hh : state.first=key := first_eq state (key::post) hm.links
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds key List.mem_cons_self
  have hz : key≠0 := by omega
  have hs : (allocate state).state=reserveSingleton state key range := by
    simp only [allocate,hh,ite_eq_right hz,hr,hu,ite_true,reserveSingleton]
  rw [hs]
  exact model state live [] post key range hm hr hu

end DynamicLexBFS.SparseSingletonModel
