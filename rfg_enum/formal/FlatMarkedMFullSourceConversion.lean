module
public import FlatMarkedMWholeOriginalCount

@[expose] public section

/-! Lossless physical FULL (T,g,Q) / actual M source (Q-g,g,T-g)
conversion and EVERY FULL-key getter. Existing native degree definitions stay intact. -/
namespace ReducibleFlow.Formal
open Classical

def flatMarkedMFullToSourceKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  standaloneValidHeaderFMMMSinglePermute (flatMarkedP2bMReduceFullKey key)

def flatMarkedMSourceToFullKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  (key.2.2+key.2.1,key.2.1,key.1+key.2.1)

theorem flat_marked_M_source_FULL_source_roundtrip (key : StandaloneValidHeaderFMMP2bMKey) :
    flatMarkedMFullToSourceKey (flatMarkedMSourceToFullKey key)=key := by
  rcases key with ⟨q,g,t⟩
  simp [flatMarkedMFullToSourceKey,flatMarkedMSourceToFullKey,
    standaloneValidHeaderFMMMSinglePermute,flatMarkedP2bMReduceFullKey]

theorem flat_marked_M_FULL_source_FULL_roundtrip (key : StandaloneValidHeaderFMMP2bMKey)
    (outBound : key.2.1≤key.1) (inBound : key.2.1≤key.2.2) :
    flatMarkedMSourceToFullKey (flatMarkedMFullToSourceKey key)=key := by
  rcases key with ⟨t,g,q⟩
  change g≤t at outBound
  change g≤q at inBound
  simp only [flatMarkedMFullToSourceKey,flatMarkedMSourceToFullKey,
    standaloneValidHeaderFMMMSinglePermute,flatMarkedP2bMReduceFullKey]
  exact Prod.ext (by change t-g+g=t; omega) (Prod.ext rfl (by change q-g+g=q; omega))

theorem flat_marked_physical_M_FULL_actual_arc_degree_bounds {V : Type}
    (vertices : FiniteListing V) (E : V → V → Prop) (x r : V) :
    let key := flatMarkedSingleMGraphFullKey vertices E x r
    key.2.1≤1 ∧ key.2.1≤key.1 ∧ key.2.1≤key.2.2 := by
  by_cases edge : E x r
  · have outPositive := (selection_size_positive_iff_exists vertices (fun v => E x v)).mpr ⟨r,edge⟩
    have inPositive := (selection_size_positive_iff_exists vertices (fun v => E v r)).mpr ⟨x,edge⟩
    simp only [flatMarkedSingleMGraphFullKey,edge,decide_true,bitValue,graphInDegree]
    exact ⟨by omega,by omega,by omega⟩
  · simp [flatMarkedSingleMGraphFullKey,edge,bitValue]

theorem flat_marked_physical_M_source_FULL_lossless {V : Type}
    (vertices : FiniteListing V) (E : V → V → Prop) (x r : V) :
    flatMarkedMSourceToFullKey (flatMarkedPhysicalMSourceKey vertices E x r)=
      flatMarkedSingleMGraphFullKey vertices E x r := by
  have bounds := flat_marked_physical_M_FULL_actual_arc_degree_bounds vertices E x r
  exact flat_marked_M_FULL_source_FULL_roundtrip (flatMarkedSingleMGraphFullKey vertices E x r)
    bounds.2.1 bounds.2.2

theorem flat_marked_physical_M_source_FULL_key_iff {V : Type}
    (vertices : FiniteListing V) (E : V → V → Prop) (x r : V)
    (key : StandaloneValidHeaderFMMP2bMKey) (outBound : key.2.1≤key.1) (inBound : key.2.1≤key.2.2) :
    flatMarkedPhysicalMSourceKey vertices E x r=flatMarkedMFullToSourceKey key ↔
      flatMarkedSingleMGraphFullKey vertices E x r=key := by
  constructor
  · intro same
    have restored := congrArg flatMarkedMSourceToFullKey same
    rw [flat_marked_physical_M_source_FULL_lossless,
      flat_marked_M_FULL_source_FULL_roundtrip key outBound inBound] at restored
    exact restored
  · intro same
    exact congrArg flatMarkedMFullToSourceKey same

noncomputable def standaloneValidHeaderFMMMFullRead
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (key : StandaloneValidHeaderFMMP2bMKey) : Int :=
  if key.2.1≤key.1 ∧ key.2.1≤key.2.2 then
    (table.lookup (flatMarkedMFullToSourceKey key)).getD 0 else 0

theorem standalone_valid_header_fmm_M_WHOLE_original_ALL_FULL_key_getters
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    standaloneValidHeaderFMMMFullRead (standaloneValidHeaderFMMMQuery s cache).1 key =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMQuery s cache).2 := by
  have actual := standalone_valid_header_fmm_M_WHOLE_original_graph_ALL_source_key_models
    s vertices size h x r hx hr xr cache valid (flatMarkedMFullToSourceKey key)
  refine ⟨?_,actual.2⟩
  unfold standaloneValidHeaderFMMMFullRead
  by_cases admissible : key.2.1≤key.1 ∧ key.2.1≤key.2.2
  · rw [ite_eq_left admissible,actual.1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    simp only [flat_marked_physical_M_source_FULL_key_iff vertices graph.val.val.val x r key admissible.1 admissible.2]
  · rw [ite_eq_right admissible]
    have empty : ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r=key then (1:Int) else 0)) =
        (flatMarkedWholeIsGraphListing vertices h x r).elements.map (fun _ => (0:Int)) := by
      apply List.map_congr_left
      intro graph _
      have missing : flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r≠key := by
        intro same
        have bounds := flat_marked_physical_M_FULL_actual_arc_degree_bounds vertices graph.val.val.val x r
        rw [same] at bounds
        exact admissible bounds.2
      exact ite_eq_right missing
    rw [empty,finite_listing_constant_integer _ 0,Int.zero_mul]

end ReducibleFlow.Formal

