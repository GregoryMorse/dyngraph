module
public import DegreeFixedPairDiagonalSum

@[expose] public section

/-! Exact numeric values of ALL four physical placement branches.
Only the isolated-isolated branch distinguishes coincidence; all original
full carriers remain in the shared unrestricted and free-matrix factor. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def degreeEndpointProfileFreeFactor (loops : Bool) (source sink middle : NumericCycleProfile) : Int :=
  (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord middle) : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord middle) (unrestrictedCycleProfileWord sink) : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord source)
      (unrestrictedCycleProfileWord (numericCycleProfileSum sink middle)) : Nat)

noncomputable def degreeEndpointPlacementNumericWeight (loops : Bool) {vertices : FiniteListing V}
    {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation)
    (profiles : EndpointFrameProfiles vertices permutation frame) (data : DegreeEndpointPlacementData frame) : Int := by
  classical
  let i := profiles.isolatedProfile
  let a := profiles.regionProfiles.sourceProfile
  let b := profiles.regionProfiles.sinkProfile
  let free := degreeEndpointProfileFreeFactor loops a b profiles.regionProfiles.middleProfile
  exact match data with
  | .inl _ => (endpointPositiveStrongSetProfileCount loops i : Int) *
      (-sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit a)) *
      (-sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit b)) * free
  | .inr (.inl _) => (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int) *
      (-sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit a)) * sccSourceProfileFixedSigned loops b * free
  | .inr (.inr (.inl _)) => (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int) *
      sccSourceProfileFixedSigned loops a * (-sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit b)) * free
  | .inr (.inr (.inr pair)) =>
      (if pair.val.snd = pair.val.fst then
        (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int)
      else (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit i)) : Int)) *
        sccSourceProfileFixedSigned loops a * sccSourceProfileFixedSigned loops b * free

theorem degree_endpoint_placement_entire_numeric_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (data : DegreeEndpointPlacementData frame) :
    degreeEndpointPlacementActualProfileWeight vertices permutation loops frame data =
      degreeEndpointPlacementNumericWeight loops frame (endpointActualFrameProfiles vertices permutation frame) data := by
  classical
  unfold degreeEndpointPlacementActualProfileWeight
  cases data with
  | inl data =>
    have first : ¬ frame.isolated.val data.fst.val.val := frame.sourceIsolatedDisjoint _ data.fst.property
    have last : ¬ frame.isolated.val data.snd.val.val := frame.sinkIsolatedDisjoint _ data.snd.property
    dsimp only [degreeEndpointFrameMarksToPair, degreeEndpointMarksMerge, degreeEndpointRegionPair,
      degreeEndpointFrameProfileContent, degreeEndpointPlacementNumericWeight, degreeEndpointProfileFreeFactor]
    rw [ite_eq_left data.fst.property, ite_eq_left data.snd.property, ite_eq_right first, ite_eq_right last]
    simp only [Int.mul_assoc, endpointFrameUnmark]
  | inr data =>
    cases data with
    | inl data =>
      have first : ¬ frame.isolated.val data.fst.val.val := frame.sourceIsolatedDisjoint _ data.fst.property
      have notSink : ¬ frame.sinkOnly.val data.snd.val.val := fun inside => frame.sinkIsolatedDisjoint _ inside data.snd.property
      dsimp only [degreeEndpointFrameMarksToPair, degreeEndpointMarksMerge, degreeEndpointRegionPair,
        degreeEndpointFrameProfileContent, degreeEndpointPlacementNumericWeight, degreeEndpointProfileFreeFactor]
      rw [ite_eq_left data.fst.property, ite_eq_right notSink, ite_eq_right first, ite_eq_left data.snd.property]
      simp only [Int.mul_assoc, endpointFrameUnmark]
    | inr data =>
      cases data with
      | inl data =>
        have notSource : ¬ frame.sourceOnly.val data.fst.val.val := fun inside => frame.sourceIsolatedDisjoint _ inside data.fst.property
        have last : ¬ frame.isolated.val data.snd.val.val := frame.sinkIsolatedDisjoint _ data.snd.property
        dsimp only [degreeEndpointFrameMarksToPair, degreeEndpointMarksMerge, degreeEndpointRegionPair,
          degreeEndpointFrameProfileContent, degreeEndpointPlacementNumericWeight, degreeEndpointProfileFreeFactor]
        rw [ite_eq_right notSource, ite_eq_left data.snd.property, ite_eq_left data.fst.property, ite_eq_right last]
        simp only [Int.mul_assoc, endpointFrameUnmark]
      | inr pair =>
        have notSource : ¬ frame.sourceOnly.val pair.val.fst.val := fun inside => frame.sourceIsolatedDisjoint _ inside pair.val.fst.property
        have notSink : ¬ frame.sinkOnly.val pair.val.snd.val := fun inside => frame.sinkIsolatedDisjoint _ inside pair.val.snd.property
        dsimp only [degreeEndpointFrameMarksToPair, degreeEndpointMarksMerge,
          degreeEndpointFrameProfileContent, degreeEndpointPlacementNumericWeight, degreeEndpointProfileFreeFactor]
        rw [ite_eq_right notSource, ite_eq_right notSink, ite_eq_left pair.val.fst.property, ite_eq_left pair.val.snd.property]
        by_cases same : pair.val.snd = pair.val.fst
        · rw [ite_eq_left (congrArg Subtype.val same), ite_eq_left same]
          simp only [Int.mul_assoc, endpointFrameUnmark]
        · have different : pair.val.snd.val ≠ pair.val.fst.val := fun equal => same (Subtype.ext equal)
          rw [ite_eq_right different, ite_eq_right same]
          simp only [Int.mul_assoc, endpointFrameUnmark]

theorem degree_source_sink_entire_unpointed_numeric_placements (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        ((degreeEndpointPlacementDataListing vertices permutation frame).elements.map
          (degreeEndpointPlacementNumericWeight loops frame (endpointActualFrameProfiles vertices permutation frame))).sum)).sum := by
  rw [degree_source_sink_entire_unpointed_four_placement_profiles vertices permutation loops]
  exact congrArg List.sum (List.map_congr_left (l := (endpointUnmarkedFrameListing vertices permutation).elements)
    (fun frame _ => congrArg List.sum (List.map_congr_left (l := (degreeEndpointPlacementDataListing vertices permutation frame).elements)
      (fun data _ => degree_endpoint_placement_entire_numeric_weight vertices permutation loops frame data))))

end ReducibleFlow.Formal

