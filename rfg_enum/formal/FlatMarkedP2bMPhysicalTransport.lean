module
public import FlatMarkedP2bMWholeNativeCount
public import FlatMarkedP2PhysicalTransport

@[expose] public section

/-! P2bM on arbitrary original physical cone labels. All FULL root degree,
root-return incidence and FULL return degree coordinates survive BOTH transports. -/
namespace ReducibleFlow.Formal
universe u w
open Classical

noncomputable def flatMarkedP2bMConeFullKey {V : Type u} (vertices : FiniteListing V) (portal r : V)
    (cone : FlatMarkedP2SavedConeOn V portal r) : StandaloneValidHeaderFMMP2bMKey :=
  (flatMarkedConePortalDegree vertices portal cone.val,
    bitValue (decide (cone.val.fst.val.val portal r)),graphInDegree vertices cone.val.fst.val.val r)

def flatMarkedP2bMReduceFullKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  (key.1-key.2.1,key.2.1,key.2.2-key.2.1)

noncomputable def flatMarkedP2bMConeSourceKey {V : Type u} (vertices : FiniteListing V) (portal r : V)
    (cone : FlatMarkedP2SavedConeOn V portal r) : StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedP2bMReduceFullKey (flatMarkedP2bMConeFullKey vertices portal r cone)

theorem flat_marked_P2bM_saved_cone_transport_ALL_FULL_coordinates
    {V : Type u} {W : Type w} (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    {portal r : V} {targetPortal targetReturn : W} (roots : labels.forward portal = targetPortal)
    (returns : labels.forward r = targetReturn) (cone : FlatMarkedP2SavedConeOn V portal r) :
    flatMarkedP2bMConeFullKey source portal r cone = flatMarkedP2bMConeFullKey target targetPortal targetReturn
      (flatMarkedP2SavedConeTransport labels roots returns cone) := by
  let iso := transportedRelationIso labels cone.val.fst.val.val
  have degree := selection_size_marked_relabel source target labels
    (fun v => cone.val.fst.val.val portal v)
    (fun v => (flatMarkedP2SavedConeTransport labels roots returns cone).val.fst.val.val targetPortal v)
    (fun v => by
      change transportedRelation labels cone.val.fst.val.val targetPortal (labels.forward v) ↔ cone.val.fst.val.val portal v
      rw [← roots]; exact (iso.edge_iff portal v).symm)
  have shot : (flatMarkedP2SavedConeTransport labels roots returns cone).val.snd.val targetPortal ↔ cone.val.snd.val portal := by
    change cone.val.snd.val (labels.backward targetPortal) ↔ cone.val.snd.val portal
    rw [← roots,labels.left_inverse]
  have hit : (flatMarkedP2SavedConeTransport labels roots returns cone).val.fst.val.val targetPortal targetReturn ↔
      cone.val.fst.val.val portal r := by
    change transportedRelation labels cone.val.fst.val.val targetPortal targetReturn ↔ cone.val.fst.val.val portal r
    rw [← roots,← returns]
    exact (iso.edge_iff portal r).symm
  unfold flatMarkedP2bMConeFullKey flatMarkedConePortalDegree
  apply Prod.ext
  · rw [degree,propext shot]
  · apply Prod.ext
    · rw [propext hit]
    · exact flat_marked_P2_saved_cone_transport_FULL_degree source target labels roots returns cone

public theorem codedSourceKey (k : Nat) (code : FlatMarkedP2IndependentConeCode (none : Option (Fin k))) :
    flatMarkedP2bMConeSourceKey (sumListing unitListing (optionListing (finListing k))) (.inl ()) (.inr none)
      ((flatMarkedP2SavedConeCodeLabels none).forward code) =
      flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2 := by
  have full := flat_marked_P2bM_actual_source_FULL_literal_degrees_lossless
    (optionListing (finListing k)) none code.1 code.2
  have codedFull : flatMarkedP2bMConeFullKey (sumListing unitListing (optionListing (finListing k))) (.inl ()) (.inr none)
      ((flatMarkedP2SavedConeCodeLabels none).forward code) =
      (selectionSize (sumListing unitListing (optionListing (finListing k))).elements
        (fun v => code.1.val.val.val (.inl ()) v) + bitValue (decide (code.2.val (.inl ()))),
        bitValue (decide (code.1.val.val.val (.inl ()) (.inr none))),
        graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none)) := by
    unfold flatMarkedP2bMConeFullKey flatMarkedConePortalDegree
    simp only [bit_value_decide]
    rfl
  have recovered := full.trans codedFull.symm
  unfold flatMarkedP2bMConeSourceKey
  rw [← recovered]
  simp only [flatMarkedP2bMReduceFullKey,Nat.add_sub_cancel]

theorem standalone_valid_header_fmm_P2bM_query_WHOLE_arbitrary_physical_cone_count
    {V : Type u} {Other : Type} (vertices : FiniteListing V) (portal r : V) (different : r ≠ portal)
    (k : Nat) (size : vertices.elements.length = k+2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 observe =
      ((flatMarkedP2SavedConePhysicalListing vertices portal r).elements.map (fun cone =>
        observe (flatMarkedP2bMConeSourceKey vertices portal r cone))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2bMQuery (k+2) cache).2 := by
  let canonical := sumListing unitListing (optionListing (finListing k))
  let coordinates := flatMarkedP2PhysicalRootReturnLabels vertices portal r different k size
  have roles := flat_marked_P2_physical_root_return_labels_exact vertices portal r different k size
  let coded := flatMarkedP2SavedConeCodeLabels (none : Option (Fin k))
  let physical := flatMarkedP2SavedConePhysicalLabels coordinates.symm
    (label_iso_backward_root coordinates roles.1) (label_iso_backward_root coordinates roles.2)
  let labels := coded.trans physical
  have moved := weighted_sum_relabel_integer (flatMarkedP2WholeShooterListing k)
    (flatMarkedP2SavedConePhysicalListing vertices portal r) labels
    (fun code => observe (flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2))
    (fun cone => observe (flatMarkedP2bMConeSourceKey vertices portal r cone)) (fun code => by
      have full := flat_marked_P2bM_saved_cone_transport_ALL_FULL_coordinates canonical vertices coordinates.symm
        (label_iso_backward_root coordinates roles.1) (label_iso_backward_root coordinates roles.2) (coded.forward code)
      have reduced := congrArg flatMarkedP2bMReduceFullKey full
      exact congrArg observe ((codedSourceKey k code).symm.trans reduced))
  have native := standalone_valid_header_fmm_P2bM_query_WHOLE_literal_graph_shooter_count k cache valid observe
  exact ⟨native.1.trans moved,native.2⟩

end ReducibleFlow.Formal

