module
public import SelfcoreOriginalOuterACompleteChain
public import SelfcoreASourceWholePhysicalIso
public import SelfcoreSourceNativeWholeChainOrder

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)


/-! Original graphs now reach the actual Fin-pinned outer alphabet, carrying
their entire recovered literal chain and its actual outer matrix. -/
noncomputable def selfcoreOriginalOuterACompletePinnedNativeGraph :=
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  selfcoreASourcePinnedPhysicalGraph (markedLevelVertices state)
    (markedLevelLabel state state.header) (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    child.vertices child.point (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked) child.returned
    (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterACompletePinnedWholeGraphIso :
    GraphIso state.relation
      (selfcoreOriginalOuterACompletePinnedNativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val.val :=
  (selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).trans
    (selfcoreASourceWholePhysicalGraphIso (markedLevelVertices state)
      (markedLevelLabel state state.header) (markedLevelLabel state m)
      (selfcore_original_outer_A_marked_child_proper state m terminal least)
      (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).vertices
      (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).point
      (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
      (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).returned
      (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion))

theorem selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates :
    (selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward state.header=
      selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin ((subtypeListing (markedLevelVertices state)
        (fun a => a≠markedLevelLabel state state.header ∧ a≠markedLevelLabel state m)).elements.length+2))
        (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).point ⟨0,by omega⟩ ∧
    (selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward m=
      .inr (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).mark := by
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  let pin := selfcoreASourceWholePhysicalGraphIso (markedLevelVertices state)
    (markedLevelLabel state state.header) (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    child.vertices child.point (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked) child.returned
    (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)
  have coords := selfcore_A_source_WHOLE_physical_header_child_body_coordinates (markedLevelVertices state)
    (markedLevelLabel state state.header) (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    child.vertices child.point (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked) child.returned
    (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)
  constructor
  · change pin.forward ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward state.header)=_
    rw [selfcore_original_outer_A_COMPLETE_whole_code_original_header_coordinate]
    exact coords.1
  · change pin.forward ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward m)=_
    rw [selfcore_original_outer_A_COMPLETE_whole_code_original_mark_coordinate]
    exact coords.2 child.mark

theorem selfcore_original_outer_A_COMPLETE_pinned_ALL_original_edges (a b : state.carrier) :
    state.relation a b ↔
      (selfcoreOriginalOuterACompletePinnedNativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val.val
        ((selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a)
        ((selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward b) :=
  (selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).edge_iff a b

theorem selfcore_original_outer_A_COMPLETE_pinned_BOTH_physical_inverse_maps :
    (∀ a,(selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward
      ((selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a)=a) ∧
    (∀ b,(selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward
      ((selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward b)=b) :=
  ⟨(selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).left_inverse,
    (selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).right_inverse⟩

noncomputable def selfcoreOriginalOuterACompletePinnedLiteralCode :
    (primitive : FlatMarkedWholeValidGraph
      (Fin ((subtypeListing (markedLevelVertices state)
        (fun a => a≠markedLevelLabel state state.header ∧ a≠markedLevelLabel state m)).elements.length+2))
      ⟨0,by omega⟩ ⟨1,by omega⟩) ×
    SelfcoreLiteralNativeWholeMatrixCode
      (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
      (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion)
      (selectionSize (finListing _).elements (fun a => primitive.val.val ⟨1,by omega⟩ a)) := by
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  let pinned := (selfcoreASourcePinnedPrimitiveMatrixLabels (markedLevelVertices state)
    (markedLevelLabel state state.header) (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)).forward
      ⟨selfcoreOriginalOuterAPhysicalPrimitive state valid m marked,
        selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion⟩
  exact ⟨pinned.fst,⟨selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion,pinned.snd⟩⟩

theorem selfcore_original_outer_A_COMPLETE_pinned_literal_producer_ENTIRE_graph_exact :
    (selfcoreOriginalOuterACompletePinnedNativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val.val=
      (selfcoreLiteralNativeChainOuterGraph
        (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
        (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion)
        (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion).snd.fst
        (subtypeListing (markedLevelVertices state)
          (fun a => a≠markedLevelLabel state state.header ∧ a≠markedLevelLabel state m)).elements.length
        (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion).fst
        (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion).snd.snd).val := rfl

end
end ReducibleFlow.Formal

