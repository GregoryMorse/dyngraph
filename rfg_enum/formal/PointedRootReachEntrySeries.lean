module
public import PointedRootReachUnlabeledSource

@[expose] public section

/-! Literal pointed-initially native output table, every original graph
count/getter/length and every sufficient-bound prefix. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def pointedInitiallyNativeSeries (loops : Bool) (bound : Nat) : List Int :=
  unlabeledOgfToIntsSource (unlabeledOgfSource (pointedRootReachGgfSource loops bound))

theorem pointed_initially_native_series_length (loops : Bool) (bound : Nat) :
    (pointedInitiallyNativeSeries loops bound).length = bound + 1 := by
  rw [pointedInitiallyNativeSeries, unlabeledOgfToIntsSource, List.length_map,
    unlabeled_ogf_source_length, pointed_root_reach_ggf_source_length]

theorem pointed_initially_native_whole_rooted_getter (vertices : FiniteListing V) (h : V) (loops : Bool)
    (bound : Nat) (bounded : vertices.elements.length < bound + 1) :
    (pointedInitiallyNativeSeries loops bound).getD vertices.elements.length 0 =
      ((rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length : Int) :=
  entry_reach_unlabeled_to_ints_whole_rooted_getter vertices h loops bound bounded

theorem pointed_initially_native_whole_orbit_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (pointedInitiallyNativeSeries loops bound).getD row 0 = (entryReachOrbitCount (finListing row) loops : Int) := by
  have counted := entry_reach_unlabeled_to_ints_whole_orbit_getter (finListing row) loops bound
    (by rw [fin_listing_length]; exact bounded)
  rw [fin_listing_length] at counted
  exact counted

theorem pointed_initially_native_every_bound_getter (loops : Bool) (first second row : Nat)
    (firstBound : row < first + 1) (secondBound : row < second + 1) :
    (pointedInitiallyNativeSeries loops first).getD row 0 = (pointedInitiallyNativeSeries loops second).getD row 0 := by
  rw [pointed_initially_native_whole_orbit_getter loops first row firstBound,
    pointed_initially_native_whole_orbit_getter loops second row secondBound]

theorem pointed_initially_native_internal_empty (loops : Bool) (bound : Nat) :
    (pointedInitiallyNativeSeries loops bound).getD 0 0 = 0 :=
  entry_reach_unlabeled_to_ints_whole_empty_getter loops bound

end ReducibleFlow.Formal

