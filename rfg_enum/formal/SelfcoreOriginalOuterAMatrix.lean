module
public import SelfcoreOriginalOuterAShape

@[expose] public section

/-! Actual outer A physical arcs supply the full mandatory matrix and
reconstruct the original graph on the one-child physical carrier. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreOriginalAGraphInLiteralFrame {Q C : Type}
    (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (graph : SingleEntryInflationGraph primitive.val.val (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
        ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val) :
    SelfcoreIndependentFixedReturnGraph (selfcoreIndependentCountedAFrame h child targets body point primitive returned) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  let data := singleEntryInflationGraphToData entryIn graph
  have relationRecovered := congrArg Subtype.val
    (single_entry_inflation_graph_roundtrip entryIn primitive.val.property.2.2 graph)
  change singleEntryInflationRelation data=graph.val at relationRecovered
  have strong : Strong graph.val := by
    have assembled := single_entry_inflation_strong data entryIn primitive.val.property.2.2 primitive.val.property.1
    rw [relationRecovered] at assembled
    exact assembled
  refine ⟨graph,?_,?_⟩
  · intro q
    by_cases isChild : q=child
    · subst q
      simpa [selfcoreIndependentCountedAFrame,
        selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns] using childReturn
    · have singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point q isChild
      have exterior : ∃ b : SelfcoreNativeOneChildCarrier Q child C,selfcoreNativeOneChildLabel child b≠q := by
        refine ⟨.inr point,?_⟩
        exact Ne.symm isChild
      simp only [selfcoreIndependentCountedAFrame,
        selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,dite_eq_right isChild]
      funext a b
      apply propext
      cases a with
      | none =>
        cases b with
        | none => exact Iff.rfl
        | some b => exact Iff.rfl
      | some a =>
        cases b with
        | none =>
          change (∃ b : SelfcoreNativeOneChildCarrier Q child C,selfcoreNativeOneChildLabel child b≠q ∧ graph.val a.val b) ↔ True
          constructor
          · intro _; trivial
          · intro _
            obtain ⟨outside,notMember⟩ := exterior
            obtain ⟨_source,member,target,notTarget,edge⟩ := strong_region_has_exit
              (S := fun b => selfcoreNativeOneChildLabel child b=q) (t := a.val) (h := outside)
              strong a.property notMember
            have same := (singleton _ member).trans (singleton a.val a.property).symm
            exact ⟨target,notTarget,same ▸ edge⟩
        | some b =>
          change graph.val a.val b.val ↔ False
          have same := (singleton a.val a.property).trans (singleton b.val b.property).symm
          exact ⟨fun edge => graph.property.1 b.val (same ▸ edge),False.elim⟩
  · intro q a r impossible
    cases impossible

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

noncomputable def selfcoreOriginalOuterAChildReturn :=
  selfcoreActualTowerReturnGraph state loopless (markedLevelLabel state state.header) (markedLevelLabel state m)
    (Ne.symm (selfcore_original_outer_A_marked_child_proper state m terminal least)) (markedLevelLabel state m)

noncomputable def selfcoreOriginalOuterACanonicalPhysicalGraph :=
  selfcoreCanonicalOneChildOriginalGraphTransport
    (markedLevelLabel state) (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1)
    (markedLevelLabel state m)
    (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion)
    (markedTowerLevelGraph state loopless)

theorem selfcore_original_outer_A_canonical_child_return_ALL_native_cells :
    returnRelation (selfcoreOriginalOuterACanonicalPhysicalGraph state loopless shape m marked marks terminal least frame finalRegion).val
      (fun a => selfcoreNativeOneChildLabel (markedLevelLabel state m) a=markedLevelLabel state m)
      ⟨selfcoreNativeOneChildEntry (markedLevelLabel state m)
          (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
            SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m)) (markedLevelLabel state m),
        selfcore_native_one_child_ALL_entries_exact _ _ _⟩=
    (selfcoreNativeOneChildReturnGraph (markedLevelLabel state m)
      (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
        SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
      (selfcoreOriginalOuterAChildReturn state loopless m terminal least)).graph.val := by
  funext a b
  apply propext
  let labels := selfcoreNativeOneChildCellLabels (C := SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m)) (markedLevelLabel state m)
  have mapRight : ∀ a,Option.map labels.forward (Option.map labels.backward a)=a := by
    intro a
    cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  have recovered := selfcore_canonical_one_child_physical_return_relation_ALL_original_cells
    (markedLevelLabel state) (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1)
    (markedLevelLabel state m)
    (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion)
    state.relation (Option.map labels.backward a) (Option.map labels.backward b)
  rw [mapRight a,mapRight b] at recovered
  exact recovered

noncomputable def selfcoreOriginalOuterAOriginalFixedGraph :=
  selfcoreOriginalAGraphInLiteralFrame (markedLevelLabel state state.header) (markedLevelLabel state m)
    (markedLevelVertices state) (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
    (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
      SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least)
    (selfcoreOriginalOuterACanonicalPhysicalGraph state loopless shape m marked marks terminal least frame finalRegion)
    (selfcore_original_outer_A_canonical_child_return_ALL_native_cells state loopless shape m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterAExtractedMatrix :=
  (selfcoreIndependentAOriginalGraphLabels (markedLevelLabel state state.header) (markedLevelLabel state m)
    (markedLevelVertices state) (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
    (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
      SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)).forward
    (selfcoreOriginalOuterAOriginalFixedGraph state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterANativeGraph :=
  selfcoreIndependentCountedAGraph (markedLevelLabel state state.header) (markedLevelLabel state m)
    (markedLevelVertices state) (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
    (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
      SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least)
    (selfcore_original_outer_A_marked_child_proper state m terminal least) (selfcoreOriginalOuterAExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)

theorem selfcore_original_outer_A_actual_matrix_native_graph_ENTIRE_canonical_graph :
    (selfcoreOriginalOuterANativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val=(selfcoreOriginalOuterACanonicalPhysicalGraph state loopless shape m marked marks terminal least frame finalRegion).val :=
  selfcore_independent_A_original_graph_extract_native_assemble_ALL_edges (markedLevelLabel state state.header) (markedLevelLabel state m)
    (markedLevelVertices state) (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
    (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
      SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    (selfcoreOriginalOuterAOriginalFixedGraph state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterAActualGraphIso : GraphIso state.relation (selfcoreOriginalOuterANativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val := by
  let original := selfcoreCanonicalOneChildPhysicalGraphIso
    (markedLevelLabel state) (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1)
    (markedLevelLabel state m)
    (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion) state.relation
  have decoded := selfcore_original_outer_A_actual_matrix_native_graph_ENTIRE_canonical_graph state loopless shape valid m marked marks terminal least frame finalRegion
  refine ⟨original.forward,original.backward,original.left_inverse,original.right_inverse,?_⟩
  intro a b
  exact (original.edge_iff a b).trans (Iff.of_eq (congrFun (congrFun decoded (original.forward a)) (original.forward b))).symm

theorem selfcore_original_outer_A_actual_matrix_WHOLE_original_ALL_edges (a b) :
    state.relation a b ↔ (selfcoreOriginalOuterANativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a) ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward b) :=
  (selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).edge_iff a b

theorem selfcore_original_outer_A_actual_matrix_BOTH_physical_inverse_maps :
    (∀ a,(selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a)=a) ∧
    (∀ b,(selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward b)=b) :=
  ⟨(selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).left_inverse,(selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).right_inverse⟩

theorem selfcore_original_outer_A_actual_matrix_original_header_coordinate :
    (selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward state.header=
      selfcoreNativeOneChildEntry (markedLevelLabel state m)
        (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
          SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m)) (markedLevelLabel state state.header) := by
  have entry := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel state) (markedLevelEntry state) (fun q => (marked_level_entry_spec state q).1)
    (markedLevelLabel state m)
    (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion)
    (markedLevelLabel state state.header)
  rw [marked_level_entry_root] at entry
  exact entry

theorem selfcore_original_outer_A_actual_matrix_original_mark_coordinate :
    (selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward m=(.inr ⟨m,rfl⟩ : SelfcoreNativeOneChildCarrier (MarkedLevelVertex state) (markedLevelLabel state m)
      (SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))) := by
  change (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel state) (markedLevelEntry state)
    (fun q => (marked_level_entry_spec state q).1) (markedLevelLabel state m)
    (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion)).forward m=_
  simp [selfcoreCanonicalOneChildPhysicalLabels]

end

end ReducibleFlow.Formal

