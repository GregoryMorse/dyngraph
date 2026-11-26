module
public import SelfcoreActualCanonicalMinimumShooterLabels

@[expose] public section

/-! Actual marked return levels supply the literal M primitive, physical
one-child native graph and genuine child return relation. -/
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def selfcoreActualOriginalMPrimitive
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) (valid : state.AllMarksValid)
    (q : MarkedLevelVertex (block.returnState state)) (fat : MarkedLevelFatChild (block.returnState state) q) :
  FlatMarkedWholeIsGraph (MarkedLevelVertex (block.returnState state))
    (markedLevelLabel (block.returnState state) (block.returnState state).header) q
    (markedLevelLabel (block.returnState state) none) := by
  have childValid := ((marked_level_peel_states_iff state block).mp valid).2
  have levelValid := ((marked_level_joint_conjunction (block.returnState state)).mp childValid).1 q fat.2
  refine ⟨⟨⟨markedLevelRelation (block.returnState state),marked_level_strong _,marked_level_flat _,
    marked_level_relation_loopless _⟩,levelValid⟩,?_,?_⟩
  · intro b edge
    exact (marked_level_return_sole_exit state block b).mp edge
  · exact marked_level_return_survivors_strong state block

noncomputable def selfcoreActualOriginalMCanonicalGraph
    (state : MarkedStrongState.{0}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (block.returnState state) a=r →
      a=markedLevelEntry (block.returnState state) r) :=
  selfcoreCanonicalOneChildOriginalGraphTransport
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun r => (marked_level_entry_spec (block.returnState state) r).1) q singleton
    (markedTowerLevelGraph (block.returnState state) loopless)

noncomputable def selfcoreActualOriginalMChildReturn
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state)) :=
  selfcoreActualTowerReturnGraph (block.returnState state) loopless
    (markedLevelLabel (block.returnState state) (block.returnState state).header)
    (markedLevelLabel (block.returnState state) none) (marked_level_return_header_different state block) q

theorem selfcore_actual_original_M_canonical_child_return_ALL_native_cells
    (state : MarkedStrongState.{0}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (block.returnState state) a=r →
      a=markedLevelEntry (block.returnState state) r) :
  returnRelation (selfcoreActualOriginalMCanonicalGraph state block loopless q singleton).val
    (fun a => selfcoreNativeOneChildLabel q a=q)
    ⟨selfcoreNativeOneChildEntry q
        (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
          SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q) q,
      selfcore_native_one_child_ALL_entries_exact q _ q⟩=
    (selfcoreNativeOneChildReturnGraph q
      (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
      (subtypeListing (block.returnState state).vertices (fun a => markedLevelLabel (block.returnState state) a=q))
      (selfcoreActualOriginalMChildReturn state block loopless q)).graph.val := by
  funext a b
  apply propext
  let labels := selfcoreNativeOneChildCellLabels (C := SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q) q
  have mapRight : ∀ a,Option.map labels.forward (Option.map labels.backward a)=a := by
    intro a
    cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  have recovered := selfcore_canonical_one_child_physical_return_relation_ALL_original_cells
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun r => (marked_level_entry_spec (block.returnState state) r).1) q singleton
    (block.returnState state).relation (Option.map labels.backward a) (Option.map labels.backward b)
  rw [mapRight a,mapRight b] at recovered
  exact recovered

noncomputable def selfcoreActualOriginalMMinimumAssignment
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)
    (source : {a : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q //
      (selfcoreActualOriginalMChildReturn state block loopless q).graph.val (some a) none}) : Fin (d+1) :=
  selfcoreActualMinimumAssignment state d frame
    ((selfcoreActualCanonicalReturnShooterMinimumLabels state block loopless q different fat d frame parentRegion childRegion).forward source)

theorem selfcore_actual_original_M_native_carrier_ALL_minimum_physical_return_shots
    (state : MarkedStrongState.{0}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (block.returnState state) a=r →
      a=markedLevelEntry (block.returnState state) r)
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)
    (source : {a : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q //
      (selfcoreActualOriginalMChildReturn state block loopless q).graph.val (some a) none}) :
  (selfcoreActualOriginalMCanonicalGraph state block loopless q singleton).val (.inr source.val)
    (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
      (markedLevelLabel (block.returnState state) none)) ↔
    (selfcoreActualOriginalMMinimumAssignment state block loopless q different fat d frame parentRegion childRegion source).val<d := by
  let labels := selfcoreCanonicalOneChildPhysicalLabels
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun r => (marked_level_entry_spec (block.returnState state) r).1) q singleton
  have entries := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun r => (marked_level_entry_spec (block.returnState state) r).1) q singleton
    (markedLevelLabel (block.returnState state) none)
  have target := (congrArg labels.backward entries).symm.trans
    (labels.left_inverse (markedLevelEntry (block.returnState state) (markedLevelLabel (block.returnState state) none)))
  rw [marked_tower_return_entry_fresh state block] at target
  change (block.returnState state).relation source.val.val (labels.backward _ ) ↔ _
  rw [target]
  exact (selfcore_actual_canonical_RETURN_shooter_minimum_ALL_native_physical_masks
    state block loopless q different fat d frame parentRegion childRegion source).symm

noncomputable def selfcoreActualOriginalMExtractedRawMatrix
    (state : MarkedStrongState.{0}) (block : MarkedPeelBlock state) (valid : state.AllMarksValid)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (block.returnState state) a=r →
      a=markedLevelEntry (block.returnState state) r)
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)
    (previous : List (List Nat × Nat)) :=
  let noFresh : markedLevelLabel (block.returnState state) none≠q := by
    have unmarked := ((markedLevelPhysicalReturnSpec state block).proper _ rfl).2
    exact fun same => unmarked (same.symm ▸ fat.2)
  selfcoreOriginalMExtractRawFromPhysicalGraph
    (markedLevelLabel (block.returnState state) (block.returnState state).header) q
    (markedLevelLabel (block.returnState state) none) different
    (marked_level_return_header_different state block) noFresh
    (markedLevelVertices (block.returnState state))
    (subtypeListing (block.returnState state).vertices (fun a => markedLevelLabel (block.returnState state) a=q))
    (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
      SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
    (selfcoreActualOriginalMPrimitive state block valid q fat)
    (selfcoreActualOriginalMChildReturn state block loopless q) d
    (selfcoreActualOriginalMMinimumAssignment state block loopless q different fat d frame parentRegion childRegion)
    previous (selfcoreActualOriginalMCanonicalGraph state block loopless q singleton)
    (selfcore_actual_original_M_canonical_child_return_ALL_native_cells state block loopless q singleton)
    (selfcore_actual_original_M_native_carrier_ALL_minimum_physical_return_shots
      state block loopless q singleton different fat d frame parentRegion childRegion)

end ReducibleFlow.Formal

