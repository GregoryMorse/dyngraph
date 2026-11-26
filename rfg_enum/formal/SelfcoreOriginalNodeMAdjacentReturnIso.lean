module
public import SelfcoreOriginalNodeMLiteralNativeChoice

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_nodeRegionExt (state : MarkedStrongState.{0})
    (first second : OriginalTowerReturnNode state) (same : first.region=second.region) : first=second := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  rcases first with ⟨region,entry,descent,outside⟩
  rcases second with ⟨other,otherEntry,otherDescent,otherOutside⟩
  change region=other at same
  cases same
  have values := hierarchy_descent_header_unique hierarchy flow descent otherDescent
  have entries : entry=otherEntry := Subtype.ext values
  cases entries
  rfl

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
  (loopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (region : next.region=originalTowerChildRegion state node q)

include fat in
public theorem portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh : markedLevelLabel (node.returnState state) none≠q := by
  intro same
  obtain ⟨a,marked,member⟩ := fat.2
  have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
  rw [fresh] at marked
  exact marked

noncomputable def selfcoreOriginalNodeMAdjacentBodyLabels :
    LabelIso (SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      {a : state.carrier // next.region a} :=
  let labels := originalTowerChildLabels state node q (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat)
  labels.trans {
    forward := fun a => ⟨a.val,region.symm ▸ a.property⟩
    backward := fun a => ⟨a.val,region ▸ a.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }

include different in
theorem selfcore_original_node_M_adjacent_body_root :
    (selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next region).forward
      ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩=next.entry := by
  obtain ⟨witness,d,entry,witnessRegion,value⟩ := original_tower_child_node_exists state node q different fat
  have equal := portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_nodeRegionExt state witness next (witnessRegion.trans region.symm)
  have pointEq : d.val=next.entry.val := value.symm.trans (congrArg (fun n => n.entry.val) equal)
  apply Subtype.ext
  change ((originalTowerChildLabels state node q (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat)).forward
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩).val = next.entry.val
  simp only [originalTowerChildLabels,entry]
  exact pointEq

include different in
noncomputable def selfcoreOriginalNodeMAdjacentReturnGraphIso :
    GraphIso (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (next.returnState state).relation := by
  let labels := selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next region
  let evidence := original_tower_child_node_exists state node q different fat
  let witness := Classical.choose evidence
  let d := Classical.choose (Classical.choose_spec evidence)
  have entry := (Classical.choose_spec (Classical.choose_spec evidence)).1

  have member : markedLevelLabel (node.returnState state) (some d)=q := by
    rw [← entry]
    exact (marked_level_entry_spec (node.returnState state) q).1
  let physical := originalTowerChildReturnIso state node q (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat) d member
  have oldEntry : (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
      SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)=⟨some d,member⟩ := Subtype.ext entry
  have rootEq := selfcore_original_node_M_adjacent_body_root state node q different fat next region
  refine ⟨Option.map labels.forward,Option.map labels.backward,
    label_iso_option_roundtrip labels,label_iso_option_roundtrip labels.symm,?_⟩
  intro a b
  have old : (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val a b ↔
    returnRelation (node.returnState state).relation
      (fun v => markedLevelLabel (node.returnState state) v=q) ⟨some d,member⟩ a b := by
    change returnRelation (node.returnState state).relation
      (fun v => markedLevelLabel (node.returnState state) v=q)
      ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ a b ↔ _
    rw [oldEntry]
  apply old.trans
  have all := physical.edge_iff a b
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change b=⟨some d,member⟩ ↔ labels.forward b=next.entry
      rw [← rootEq,oldEntry]
      exact ⟨congrArg labels.forward,label_iso_injective labels⟩
  | some a =>
    rcases a with ⟨a,selected⟩
    cases a with
    | none => exact False.elim (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat selected)
    | some a =>
      cases b with
      | some b =>
        rcases b with ⟨b,selectedB⟩
        cases b with
        | none => exact False.elim (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat selectedB)
        | some b => exact Iff.rfl
      | none =>
        change _ ↔ ∃ b,¬ next.region b ∧ state.relation a.val b
        rw [region]
        exact all

theorem selfcore_original_node_M_adjacent_return_fresh :
    (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region).forward none=none := rfl

theorem selfcore_original_node_M_adjacent_return_root :
    (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region).forward
      (some (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q))=(next.returnState state).header :=
  congrArg some (selfcore_original_node_M_adjacent_body_root state node q different fat next region)

theorem selfcore_original_node_M_adjacent_return_ALL_body_coordinates
    (a : {v // node.region v}) (member : markedLevelLabel (node.returnState state) (some a)=q) :
    (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region).forward
      (some ⟨some a,member⟩)=some (⟨a.val,region.symm ▸ (show originalTowerChildRegion state node q a.val from ⟨a,rfl,member⟩)⟩ : {v // next.region v}) := rfl

noncomputable def selfcoreOriginalNodeMAdjacentPhysicalReturn :
    SelfcoreTowerReturnGraph {a : state.carrier // next.region a} next.entry := by
  let old := selfcoreOriginalNodeMChildReturn state node loopless q
  let graph := selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region
  have rooted := selfcore_original_node_M_adjacent_return_root state node loopless q different fat next region
  have valid := (finite_graph_iso_collapse_iff
    (optionListing (subtypeListing (node.returnState state).vertices
      (fun a => markedLevelLabel (node.returnState state) a=q)))
    (next.returnState state).vertices graph _ (old.graph.property.1 _)).mp old.graph.property.2.2
  rw [rooted] at valid
  refine ⟨⟨(next.returnState state).relation,(next.returnState state).strong,?_,valid⟩,?_,?_⟩
  · intro a edge
    have backward := (graph.symm.edge_iff a a).mp edge
    exact old.graph.property.2.1 (graph.backward a) backward
  · intro a b
    exact reach_subtype_lift a.property b.property
      (original_tower_node_strong state next a.val b.val a.property b.property)
  · intro a
    exact Iff.rfl

variable (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
  (parentRegion : frame.region d=node.region)
  (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)

public theorem minimumPhysicalCoordinates
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) :
    ((selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d frame parentRegion childRegion).forward source).val.val=
      ((selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region) (selfcore_original_node_M_adjacent_return_fresh state node loopless q different fat next region)).forward source).val.val := by
  have mapped := selfcore_return_iso_shooter_ALL_forward_physical_coordinates (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region) (selfcore_original_node_M_adjacent_return_fresh state node loopless q different fat next region) source
  rcases source with ⟨⟨a,member⟩,edge⟩
  cases a with
  | none => exact False.elim (portPrivate_SelfcoreOriginalNodeMAdjacentReturnIso_noFresh state node q fat member)
  | some a =>
    have coords := selfcore_original_node_M_adjacent_return_ALL_body_coordinates state node loopless q different fat next region a member
    have same := Option.some.inj (mapped.symm.trans coords)
    have values := congrArg Subtype.val same
    change _=a.val at values
    exact values.symm

theorem selfcore_original_node_M_adjacent_ALL_minimum_getters
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) :
    selfcoreOriginalNodeFrameMinimumAssignment state next frame (d+1) (by omega)
      (childRegion.trans region.symm) ((selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region) (selfcore_original_node_M_adjacent_return_fresh state node loopless q different fat next region)).forward source)=
    selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion source := by
  have first := selfcore_original_node_frame_minimum_RECOVERS_entire_signature state next frame (d+1) (by omega)
    (childRegion.trans region.symm) ((selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region) (selfcore_original_node_M_adjacent_return_fresh state node loopless q different fat next region)).forward source)
  have second := selfcore_actual_minimum_assignment_recovers_original_signature state d frame
    ((selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d frame parentRegion childRegion).forward source)
  have physical := minimumPhysicalCoordinates state node loopless q different fat next region d frame parentRegion childRegion source
  have same := congrArg (towerPhysicalMinimumExit state frame) physical
  apply Fin.ext
  exact congrArg (fun a : Fin (d+1) => a.val) (Option.some.inj (first.symm.trans (same.symm.trans second)))


noncomputable def selfcoreOriginalNodeMAdjacentPhysicalChainState
    (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) :
    SelfcoreNativeChainState (d+1) where
  carrier := {a : state.carrier // next.region a}
  vertices := subtypeListing state.vertices next.region
  point := next.entry
  mark := (selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next region).forward mark
  returned := selfcoreOriginalNodeMAdjacentPhysicalReturn state node loopless q different fat next region
  assignment := selfcoreOriginalNodeFrameMinimumAssignment state next frame (d+1) (by omega)
    (childRegion.trans region.symm)

noncomputable def selfcoreOriginalNodeMAdjacentTaggedStateIso
    (remaining : List SelfcoreLiteralMLevel)
    (frame : TowerPhysicalAncestorFrame state (remaining.length+2))
    (parentRegion : frame.region (remaining.length+1)=node.region)
    (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
    (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parentRegion childRegion mark)
      (selfcoreOriginalNodeMAdjacentPhysicalChainState state node loopless q different fat next region
        (remaining.length+1) frame childRegion mark) :=
  ⟨selfcoreOriginalNodeMAdjacentReturnGraphIso state node loopless q different fat next region,
    selfcore_original_node_M_adjacent_return_fresh state node loopless q different fat next region,
    selfcore_original_node_M_adjacent_return_root state node loopless q different fat next region,
    by rfl,
    selfcore_original_node_M_adjacent_ALL_minimum_getters state node loopless q different fat next region
      (remaining.length+1) frame parentRegion childRegion⟩

end
end ReducibleFlow.Formal

