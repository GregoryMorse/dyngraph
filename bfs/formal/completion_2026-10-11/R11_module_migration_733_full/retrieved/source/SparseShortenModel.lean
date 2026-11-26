module
public import SparseShortenGeometry
public import SparseShiftLinks
public import SparseEndpointInsert

@[expose] public section


set_option autoImplicit false

/-! The executed longer-range allocation preserves the full pool state.
Its next range address is proved absent from every other range record. -/
namespace DynamicLexBFS.SparseShortenModel
open SparseIntervalPool SparseIntervalModel

def reserveFirst (state : State) (key : Nat) (range : Range) : State :=
  let shifted := shift state key (key+1) range
  {shifted.1 with live:=set shifted.1.live key true}

theorem model (state : State) (live post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (key::post)) (hr : state.ranges key=some range) (hw : key<range.upper) :
    Model (reserveFirst state key range) (key::live) ((key+1)::post) := by
  have hu : SparseIntervalViews.uppers state key=some range.upper :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩
  have hproject := SparseGeometry.project state live _ hm.partition
  have hgeo := SparseShortenGeometry.reserve state.capacity state.live
    (SparseIntervalViews.uppers state) live post key range.upper hproject hu hw
  have hnew := SparseShortenGeometry.next_absent state.capacity state.live
    (SparseIntervalViews.uppers state) live post key range.upper hproject hu hw
  have hnewPost : key+1∉post := fun h => hnew (List.mem_cons_of_mem key h)
  have houtside : key+1∉0::post := by
    intro h
    rcases List.mem_cons.mp h with he | ht
    · omega
    · exact hnewPost ht
  have hv := SparseIntervalViews.shift_view state key (key+1) range
  refine ⟨?_,SparseShiftLinks.links state live [] post key (key+1) range hm hr houtside,
    SparseEndpointInsert.shift_endpoints state live [] post key (key+1) range hm hr hnewPost⟩
  apply SparseGeometry.restore
  change SparseGeometry.Model (shift state key (key+1) range).1.capacity
    (set (shift state key (key+1) range).1.live key true)
    (SparseIntervalViews.uppers (shift state key (key+1) range).1) (key::live) ((key+1)::post)
  rw [hv.1,hv.2.1,hv.2.2]
  exact hgeo

theorem allocation (state : State) (live post : List Nat) (key : Nat) (range : Range)
    (hm : Model state live (key::post)) (hr : state.ranges key=some range) (hw : key<range.upper) :
    Model (allocate state).state (key::live) ((key+1)::post) := by
  have hh : state.first=key := first_eq state (key::post) hm.links
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds key List.mem_cons_self
  have hz : key≠0 := by omega
  have he : key≠range.upper := by omega
  have hs : (allocate state).state=reserveFirst state key range := by
    simp only [allocate,hh,ite_eq_right hz,hr,ite_eq_right he,reserveFirst]
  rw [hs]
  exact model state live post key range hm hr hw

end DynamicLexBFS.SparseShortenModel
