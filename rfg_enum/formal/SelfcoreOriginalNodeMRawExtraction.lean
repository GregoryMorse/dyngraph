module
public import SelfcoreOriginalNodeChildAncestorFrames

@[expose] public section

/-! ANY original hierarchy-node level extracts an actual native raw M matrix
with its global original minimum assignment. No top-header escape premise. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_original_node_physical_return_entry_fresh
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
  markedLevelEntry (node.returnState state) (markedLevelLabel (node.returnState state) none)=none :=
  (original_tower_return_fresh_fiber state node _).mp (marked_level_entry_spec (node.returnState state) _).1

noncomputable def selfcoreOriginalNodeMCanonicalGraph
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r) :=
  selfcoreCanonicalOneChildOriginalGraphTransport
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun r => (marked_level_entry_spec (node.returnState state) r).1) q singleton
    (markedTowerLevelGraph (node.returnState state) loopless)

noncomputable def selfcoreOriginalNodeMChildReturn
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state)) :=
  selfcoreActualTowerReturnGraph (node.returnState state) loopless
    (markedLevelLabel (node.returnState state) (node.returnState state).header)
    (markedLevelLabel (node.returnState state) none) (selfcore_original_node_physical_return_header_different state node) q

theorem selfcore_original_node_M_canonical_child_return_ALL_native_cells
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r) :
  returnRelation (selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton).val
    (fun a => selfcoreNativeOneChildLabel q a=q)
    ⟨selfcoreNativeOneChildEntry q
        (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
          SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) q,
      selfcore_native_one_child_ALL_entries_exact q _ q⟩=
    (selfcoreNativeOneChildReturnGraph q
      (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q))
      (selfcoreOriginalNodeMChildReturn state node loopless q)).graph.val := by
  funext a b
  apply propext
  let labels := selfcoreNativeOneChildCellLabels (C := SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) q
  have mapRight : ∀ a,Option.map labels.forward (Option.map labels.backward a)=a := by
    intro a
    cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  have recovered := selfcore_canonical_one_child_physical_return_relation_ALL_original_cells
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun r => (marked_level_entry_spec (node.returnState state) r).1) q singleton
    (node.returnState state).relation (Option.map labels.backward a) (Option.map labels.backward b)
  rw [mapRight a,mapRight b] at recovered
  exact recovered

noncomputable def selfcoreOriginalNodeMMinimumAssignment
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) : Fin (d+1) :=
  selfcoreActualMinimumAssignment state d frame
    ((selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d frame parentRegion childRegion).forward source)

theorem selfcore_original_node_M_native_carrier_ALL_minimum_physical_return_shots
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) :
  (selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton).val (.inr source.val)
    (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      (markedLevelLabel (node.returnState state) none)) ↔
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion source).val<d := by
  let labels := selfcoreCanonicalOneChildPhysicalLabels
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun r => (marked_level_entry_spec (node.returnState state) r).1) q singleton
  have entries := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun r => (marked_level_entry_spec (node.returnState state) r).1) q singleton
    (markedLevelLabel (node.returnState state) none)
  have target := (congrArg labels.backward entries).symm.trans
    (labels.left_inverse (markedLevelEntry (node.returnState state) (markedLevelLabel (node.returnState state) none)))
  rw [selfcore_original_node_physical_return_entry_fresh state node] at target
  change (node.returnState state).relation source.val.val (labels.backward _ ) ↔ _
  rw [target]
  exact (selfcore_original_node_canonical_RETURN_shooter_minimum_ALL_native_physical_masks
    state node loopless q different fat d frame parentRegion childRegion source).symm

noncomputable def selfcoreOriginalNodeMExtractedRawMatrix
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)
    (previous : List (List Nat × Nat)) :=
  let noFresh : markedLevelLabel (node.returnState state) none≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  selfcoreOriginalMExtractRawFromPhysicalGraph
    (markedLevelLabel (node.returnState state) (node.returnState state).header) q
    (markedLevelLabel (node.returnState state) none) different
    (selfcore_original_node_physical_return_header_different state node) noFresh
    (markedLevelVertices (node.returnState state))
    (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q))
    (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
      SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
    (selfcoreOriginalNodeMPhysicalPrimitive state node valid q fat)
    (selfcoreOriginalNodeMChildReturn state node loopless q) d
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion)
    previous (selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton)
    (selfcore_original_node_M_canonical_child_return_ALL_native_cells state node loopless q singleton)
    (selfcore_original_node_M_native_carrier_ALL_minimum_physical_return_shots
      state node loopless q singleton different fat d frame parentRegion childRegion)

end ReducibleFlow.Formal

