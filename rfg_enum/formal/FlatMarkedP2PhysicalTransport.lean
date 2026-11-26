module
public import FlatMarkedLastConeReturnSave
public import FlatMarkedPhysicalConeNativeCount

@[expose] public section

/-! BOTH lossless physical-label transports for the counted P2 saved cone.
The portal and reserved return are fixed and FULL indegree is retained. -/
namespace ReducibleFlow.Formal
universe u w
open Classical

abbrev FlatMarkedP2SavedConeOn (V : Type u) (portal r : V) :=
  {cone : FlatMarkedConeData V portal // Sink cone.fst.val.val r ∧
    ∀ a, OnlyOutputNeighbor cone.fst.val.val r a → cone.snd.val a}

public theorem p2PhysicalConeExt {V : Type u} {portal : V}
    (one two : FlatMarkedConeData V portal) (graphs : one.fst = two.fst)
    (shots : one.snd.val = two.snd.val) : one = two := by
  rcases one with ⟨dag,cover⟩
  rcases two with ⟨other,second⟩
  dsimp only at graphs shots
  cases graphs
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext shots))

noncomputable def flatMarkedP2SavedConeTransport {V : Type u} {W : Type w}
    (labels : LabelIso V W) {portal r : V} {targetPortal targetReturn : W}
    (roots : labels.forward portal = targetPortal) (returns : labels.forward r = targetReturn)
    (cone : FlatMarkedP2SavedConeOn V portal r) : FlatMarkedP2SavedConeOn W targetPortal targetReturn := by
  let dag := flatMarkedSingleSourceDAGTransport labels roots cone.val.fst
  let iso := transportedRelationIso labels cone.val.fst.val.val
  let shots : CoverPredicate (Sink dag.val.val) := ⟨fun v => cone.val.snd.val (labels.backward v), by
    intro v sink
    have old := (iso_sink_iff iso (labels.backward v)).mpr (by
      change Sink dag.val.val (labels.forward (labels.backward v))
      rw [labels.right_inverse]
      exact sink)
    exact cone.val.snd.property _ old⟩
  refine ⟨⟨dag,shots⟩,?_,?_⟩
  · exact returns ▸ (iso_sink_iff iso r).mp cone.property.1
  · intro v only
    have old := (iso_only_output_neighbor iso r (labels.backward v)).mpr (by
      change OnlyOutputNeighbor dag.val.val (labels.forward r) (labels.forward (labels.backward v))
      rw [returns,labels.right_inverse]
      exact only)
    exact cone.property.2 _ old

theorem flat_marked_P2_saved_cone_transport_roundtrip {V : Type u} {W : Type w}
    (labels : LabelIso V W) {portal r : V} {targetPortal targetReturn : W}
    (roots : labels.forward portal = targetPortal) (returns : labels.forward r = targetReturn)
    (cone : FlatMarkedP2SavedConeOn V portal r) :
    flatMarkedP2SavedConeTransport labels.symm (label_iso_backward_root labels roots)
      (label_iso_backward_root labels returns) (flatMarkedP2SavedConeTransport labels roots returns cone) = cone := by
  apply Subtype.ext
  apply p2PhysicalConeExt
  · exact (flatMarkedSingleSourceDAGLabels labels roots).left_inverse cone.val.fst
  · funext v
    exact congrArg cone.val.snd.val (labels.left_inverse v)

noncomputable def flatMarkedP2SavedConePhysicalLabels {V : Type u} {W : Type w}
    (labels : LabelIso V W) {portal r : V} {targetPortal targetReturn : W}
    (roots : labels.forward portal = targetPortal) (returns : labels.forward r = targetReturn) :
    LabelIso (FlatMarkedP2SavedConeOn V portal r) (FlatMarkedP2SavedConeOn W targetPortal targetReturn) where
  forward := flatMarkedP2SavedConeTransport labels roots returns
  backward := flatMarkedP2SavedConeTransport labels.symm (label_iso_backward_root labels roots) (label_iso_backward_root labels returns)
  left_inverse := flat_marked_P2_saved_cone_transport_roundtrip labels roots returns
  right_inverse := flat_marked_P2_saved_cone_transport_roundtrip labels.symm (label_iso_backward_root labels roots)
    (label_iso_backward_root labels returns)

theorem flat_marked_P2_saved_cone_transport_FULL_degree {V : Type u} {W : Type w}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    {portal r : V} {targetPortal targetReturn : W}
    (roots : labels.forward portal = targetPortal) (returns : labels.forward r = targetReturn)
    (cone : FlatMarkedP2SavedConeOn V portal r) :
    graphInDegree source cone.val.fst.val.val r = graphInDegree target
      (flatMarkedP2SavedConeTransport labels roots returns cone).val.fst.val.val targetReturn := by
  have degree := transported_dag_mark_indegree source target labels cone.val.fst.val r
  rw [returns] at degree
  exact degree

public def p2PhysicalOptionLabels {A : Type u} {B : Type w} (labels : LabelIso A B) : LabelIso (Option A) (Option B) where
  forward := Option.map labels.forward
  backward := Option.map labels.backward
  left_inverse := fun v => by cases v with
    | none => rfl
    | some a => exact congrArg some (labels.left_inverse a)
  right_inverse := fun v => by cases v with
    | none => rfl
    | some b => exact congrArg some (labels.right_inverse b)

noncomputable def flatMarkedP2PhysicalRootReturnLabels {V : Type u}
    (vertices : FiniteListing V) (portal r : V) (different : r ≠ portal) (k : Nat)
    (size : vertices.elements.length = k + 2) : LabelIso V (Sum Unit (Option (Fin k))) :=
  let others := subtypeListing vertices (fun v => v ≠ portal)
  let canonical := optionListing (finListing k)
  let equal : others.elements.length = canonical.elements.length := by
    have population : others.elements.length = vertices.elements.length - 1 := allowed_one_length vertices portal
    rw [population, size]
    simp only [canonical, option_listing_size, fin_listing_length]
    omega
  let child := equalSizeRootedLabelIso others canonical equal ⟨r,different⟩ none
  (splitRootLabels portal).trans ((p2PhysicalOptionLabels child).trans optionSumRootLabels)

theorem flat_marked_P2_physical_root_return_labels_exact {V : Type u}
    (vertices : FiniteListing V) (portal r : V) (different : r ≠ portal) (k : Nat)
    (size : vertices.elements.length = k + 2) :
    (flatMarkedP2PhysicalRootReturnLabels vertices portal r different k size).forward portal = .inl () ∧
    (flatMarkedP2PhysicalRootReturnLabels vertices portal r different k size).forward r = .inr none := by
  constructor
  · simp only [flatMarkedP2PhysicalRootReturnLabels, LabelIso.trans, split_root_at_mark, p2PhysicalOptionLabels,
      Option.map_none, optionSumRootLabels]
  · have split : (splitRootLabels portal).forward r = some ⟨r,different⟩ := by
      simp [splitRootLabels, splitRootForward, different]
    simp only [flatMarkedP2PhysicalRootReturnLabels, LabelIso.trans, split, p2PhysicalOptionLabels,
      Option.map_some, equal_size_rooted_labels, optionSumRootLabels]

noncomputable def flatMarkedP2SavedConePhysicalListing {V : Type u}
    (vertices : FiniteListing V) (portal r : V) : FiniteListing (FlatMarkedP2SavedConeOn V portal r) :=
  subtypeListing (flatMarkedConeListing vertices portal) (fun cone => Sink cone.fst.val.val r ∧
    ∀ a, OnlyOutputNeighbor cone.fst.val.val r a → cone.snd.val a)

theorem standalone_valid_header_fmm_P2_query_WHOLE_arbitrary_physical_cone_count
    {V : Type u} {Other : Type} (vertices : FiniteListing V) (portal r : V) (different : r ≠ portal)
    (k : Nat) (size : vertices.elements.length = k + 2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe =
      ((flatMarkedP2SavedConePhysicalListing vertices portal r).elements.map (fun cone =>
        observe (graphInDegree vertices cone.val.fst.val.val r))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2Query (k + 2) cache).2 := by
  let canonical := sumListing unitListing (optionListing (finListing k))
  let coordinates := flatMarkedP2PhysicalRootReturnLabels vertices portal r different k size
  have exactRoles := flat_marked_P2_physical_root_return_labels_exact vertices portal r different k size
  let coded := flatMarkedP2SavedConeCodeLabels (none : Option (Fin k))
  let physical := flatMarkedP2SavedConePhysicalLabels coordinates.symm
    (label_iso_backward_root coordinates exactRoles.1) (label_iso_backward_root coordinates exactRoles.2)
  let labels := coded.trans physical
  have moved := weighted_sum_relabel_integer (flatMarkedP2WholeShooterListing k)
    (flatMarkedP2SavedConePhysicalListing vertices portal r) labels
    (fun code => observe (graphInDegree canonical code.1.val.val.val (.inr none)))
    (fun cone => observe (graphInDegree vertices cone.val.fst.val.val r)) (fun code => by
      have degree := flat_marked_P2_saved_cone_transport_FULL_degree canonical vertices coordinates.symm
        (label_iso_backward_root coordinates exactRoles.1) (label_iso_backward_root coordinates exactRoles.2)
        (coded.forward code)
      exact congrArg observe degree)
  have native := standalone_valid_header_fmm_P2_query_WHOLE_literal_graph_shooter_count k cache valid observe
  exact ⟨native.1.trans moved,native.2⟩

theorem standalone_valid_header_fmm_P2_query_ALL_arbitrary_physical_q_getters
    {V : Type u} {Other : Type} (vertices : FiniteListing V) (portal r : V) (different : r ≠ portal)
    (k : Nat) (size : vertices.elements.length = k + 2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) (q : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderFMMP2Query (k + 2) cache).1 q =
      (finiteCardinality ⟨subtypeListing (flatMarkedP2SavedConePhysicalListing vertices portal r)
        (fun cone => graphInDegree vertices cone.val.fst.val.val r = q)⟩ : Int) := by
  have whole := (standalone_valid_header_fmm_P2_query_WHOLE_arbitrary_physical_cone_count
    vertices portal r different k size cache valid (fun key => if key = q then 1 else 0)).1
  have unique : (((standaloneValidHeaderFMMP2Query (k + 2) cache).1).map Prod.fst).Nodup :=
    standalone_valid_header_fmm_P2_rows_unique _ _ [] List.nodup_nil
  rw [standalone_cfg_dictionary_read_whole_lookup _ unique]
  exact whole.trans (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal

