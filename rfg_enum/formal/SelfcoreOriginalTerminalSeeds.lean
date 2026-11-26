module
public import SelfcoreMSourceLiteralShooterJoin
public import SelfcoreTerminalAlphabet

@[expose] public section

/-! Actual least-fat original hierarchy node supplies the literal terminal
FS/Is alphabet. Flatness and surviving Strong come from its physical graph. -/
namespace ReducibleFlow.Formal
open Classical
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ v,state.marks v → v=state.header ∨ v=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)

include loopless in
public theorem augmentedLoopless : Loopless (node.returnState state).relation := by
  intro a edge
  cases a with
  | none => exact edge
  | some a => exact loopless a.val edge

noncomputable def selfcoreOriginalTerminalAugmentedFlat :
    FlatStrongGraph (node.returnState state).carrier (node.returnState state).header := by
  let terminal := node.returnState state
  refine ⟨terminal.relation,terminal.strong,?_,augmentedLoopless state loopless node⟩
  intro a b edge back
  have same : markedLevelLabel terminal a=markedLevelLabel terminal b :=
    component_eq_iff.mpr ⟨Reach.tail .refl edge,back⟩
  have proper : markedLevelLabel terminal a≠markedLevelLabel terminal terminal.header := by
    intro root
    exact edge.1 ((marked_level_root_fiber terminal a).mp root)
  have singleton := selfcore_terminal_all_fibers_singleton state shape m marks node least (markedLevelLabel terminal a) proper
  have aEntry := (singleton a).mp rfl
  have bEntry := (singleton b).mp same.symm
  have equal : a=b := aEntry.trans bEntry.symm
  exact augmentedLoopless state loopless node a (equal ▸ edge.2.2)

noncomputable def selfcoreOriginalTerminalBodyFlat :
    FlatStrongGraph {a : state.carrier // node.region a} node.entry := by
  let terminal := node.returnState state
  let flat := selfcoreOriginalTerminalAugmentedFlat state loopless shape m marks node least
  refine ⟨inducedRelation state.relation node.region,?_,?_,?_⟩
  · intro a b
    exact reach_subtype_lift a.property b.property (original_tower_node_strong state node a.val b.val a.property b.property)
  · intro a b edge back
    have mapped := reach_map (F := deleteVertex terminal.relation terminal.header) some (fun x y (arc : deleteVertex (inducedRelation state.relation node.region) node.entry x y) =>
      ⟨fun same => arc.1 (Option.some.inj same),fun same => arc.2.1 (Option.some.inj same),arc.2.2⟩) back
    exact flat.property.2.1 (some a) (some b)
      ⟨fun same => edge.1 (Option.some.inj same),fun same => edge.2.1 (Option.some.inj same),edge.2.2⟩ mapped
  · intro a edge
    exact loopless a.val edge

noncomputable def selfcoreOriginalTerminalExitSources : {a : state.carrier // node.region a} → Prop :=
  fun a => ∃ b,¬ node.region b ∧ state.relation a.val b

theorem selfcore_original_terminal_exit_sources_nonempty :
    ∃ a,selfcoreOriginalTerminalExitSources state node a := by
  obtain ⟨a,inside,b,outside,edge⟩ := strong_region_has_exit state.strong node.entry.property node.outsideHeader
  exact ⟨⟨a,inside⟩,b,outside,edge⟩

noncomputable def selfcoreOriginalTerminalFSReturn : SelfcoreTowerReturnGraph {a : state.carrier // node.region a} node.entry :=
  selfcoreLiteralFSTerminalReturnGraph (subtypeListing state.vertices node.region) node.entry
    (selfcoreOriginalTerminalBodyFlat state loopless shape m marks node least)
    (selfcoreOriginalTerminalExitSources state node) (selfcore_original_terminal_exit_sources_nonempty state node)

theorem selfcore_original_terminal_FS_ENTIRE_actual_return_relation :
    (selfcoreOriginalTerminalFSReturn state loopless shape m marks node least).graph.val=(node.returnState state).relation := by
  funext a b
  cases a <;> cases b <;> rfl

public def someSurvivors (C : Type) : LabelIso C {a : Option C // a≠none} where
  forward := fun a => ⟨some a,by intro same; cases same⟩
  backward := fun a => match seen : a.val with
    | none => False.elim (a.property seen)
    | some a => a
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨a,different⟩
    cases a with
    | none => exact False.elim (different rfl)
    | some a => rfl

noncomputable def selfcoreOriginalTerminalIsPrimitive
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    FlatMarkedWholeIsGraph (node.returnState state).carrier (node.returnState state).header
      (some ⟨m,least.2.1⟩) none := by
  let terminal := node.returnState state
  let mark : {a : state.carrier // node.region a} := ⟨m,least.2.1⟩
  let flat := selfcoreOriginalTerminalAugmentedFlat state loopless shape m marks node least
  refine ⟨⟨flat,?_⟩,?_,?_⟩
  · exact valid (some mark) ⟨marked,fun same => different (congrArg Subtype.val same)⟩
  · intro b edge
    cases b with
    | none => exact False.elim edge
    | some b => exact congrArg some edge
  · let labels := someSurvivors {a : state.carrier // node.region a}
    let iso : GraphIso (inducedRelation state.relation node.region)
        (inducedRelation terminal.relation (fun a => a≠none)) := {
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := fun _ _ => Iff.rfl }
    exact graph_iso_strong iso (selfcoreOriginalTerminalBodyFlat state loopless shape m marks node least).property.1


public theorem terminalMarkDifferent (different : m≠node.entry.val) :
    (some ⟨m,least.2.1⟩ : (node.returnState state).carrier)≠(node.returnState state).header := by
  intro same
  exact different (congrArg Subtype.val (Option.some.inj same))

noncomputable def selfcoreOriginalTerminalIsNativeReturn
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :=
  selfcoreLiteralIsTerminalReturnGraph (node.returnState state).header
    (some ⟨m,least.2.1⟩) none
    (terminalMarkDifferent state m node least different)
    (by intro same; cases same) (by intro same; cases same)
    (node.returnState state).vertices
    (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)

noncomputable def selfcoreOriginalTerminalIsNativeGraphIso
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    GraphIso (node.returnState state).relation
      (selfcoreOriginalTerminalIsNativeReturn state loopless shape m marks node least valid marked different).graph.val :=
  levelMarkedReturnGraphIso (selfcorePrimitiveMNativeLevel (node.returnState state).header
    (some ⟨m,least.2.1⟩) none (terminalMarkDifferent state m node least different)
    (by intro same; cases same) (by intro same; cases same)
    (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different))

theorem selfcore_original_terminal_Is_NATIVE_ENTIRE_return_ALL_edges
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) (a b) :
    (node.returnState state).relation a b ↔
      (selfcoreOriginalTerminalIsNativeReturn state loopless shape m marks node least valid marked different).graph.val
        ((selfcoreOriginalTerminalIsNativeGraphIso state loopless shape m marks node least valid marked different).forward a)
        ((selfcoreOriginalTerminalIsNativeGraphIso state loopless shape m marks node least valid marked different).forward b) :=
  (selfcoreOriginalTerminalIsNativeGraphIso state loopless shape m marks node least valid marked different).edge_iff a b

theorem selfcore_original_terminal_Is_NATIVE_fresh_coordinate
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    (selfcoreOriginalTerminalIsNativeGraphIso state loopless shape m marks node least valid marked different).forward none=none := by
  change levelReturnEncode (none : (node.returnState state).carrier) none=none
  simp [levelReturnEncode]

theorem selfcore_original_terminal_Is_ENTIRE_physical_graph
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different).val.val.val=
      (node.returnState state).relation := rfl

include marks in
theorem selfcore_original_terminal_FS_entry_mark_boundary (atEntry : m=node.entry.val) :
    ∀ a,¬ (node.returnState state).marks a := by
  intro a marked
  cases a with
  | none => exact marked
  | some a =>
    have same : a.val=m := (marks a.val marked.1).resolve_left
      (fun same => node.outsideHeader (same ▸ a.property))
    exact marked.2 (Subtype.ext (same.trans atEntry))


include least in
theorem selfcore_original_terminal_WHOLE_body_arity_at_least_two :
    2≤(subtypeListing state.vertices node.region).elements.length := by
  let vertices := subtypeListing state.vertices node.region
  obtain ⟨a,member,different⟩ := least.2.2.1
  have markIn := vertices.complete (⟨m,least.2.1⟩ : {v : state.carrier // node.region v})
  have otherIn := vertices.complete (⟨a,member⟩ : {v : state.carrier // node.region v})
  cases seen : vertices.elements with
  | nil => rw [seen] at markIn; cases markIn
  | cons first rest =>
    cases rest with
    | nil =>
      rw [seen] at markIn otherIn
      have same : a=m := congrArg Subtype.val ((List.mem_singleton.mp otherIn).trans (List.mem_singleton.mp markIn).symm)
      exact False.elim (different same)
    | cons second tail => simp only [seen,List.length_cons]; omega

variable (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
  (parentRegion : frame.region depth=node.region)

noncomputable def selfcoreOriginalTerminalFSNativeChainStart : SelfcoreNativeChainState depth :=
  selfcoreLiteralFSChainStart depth (subtypeListing state.vertices node.region) node.entry
    (selfcoreOriginalTerminalBodyFlat state loopless shape m marks node least)
    (selfcoreOriginalTerminalExitSources state node) (selfcore_original_terminal_exit_sources_nonempty state node)
    (selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion)

theorem selfcore_original_terminal_FS_NATIVE_ALL_original_minimum_getters
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreOriginalTerminalFSNativeChainStart state loopless shape m marks node least depth frame parentRegion).assignment source=
      selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source := rfl

theorem selfcore_original_terminal_FS_NATIVE_entry_mark_exact (atEntry : m=node.entry.val) :
    (selfcoreOriginalTerminalFSNativeChainStart state loopless shape m marks node least depth frame parentRegion).mark=
      (⟨m,least.2.1⟩ : {a : state.carrier // node.region a}) := Subtype.ext atEntry.symm

noncomputable def selfcoreOriginalTerminalIsSourceAssignment
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val)
    (source : {a : (node.returnState state).carrier //
      (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different).val.val.val a none}) : Fin depth :=
  match seen : source.val with
  | none => False.elim (by have edge := source.property; rw [seen] at edge; exact edge)
  | some a => selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion
      ⟨a,by have edge := source.property; rw [seen] at edge; exact edge⟩

noncomputable def selfcoreOriginalTerminalIsNativeChainStart
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) : SelfcoreNativeChainState depth :=
  selfcoreLiteralIsChainStart depth (node.returnState state).header (some ⟨m,least.2.1⟩) none
    (terminalMarkDifferent state m node least different) (by intro same; cases same) (by intro same; cases same)
    (node.returnState state).vertices
    (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)
    (selfcoreOriginalTerminalIsSourceAssignment state loopless shape m marks node least depth frame parentRegion valid marked different)

theorem selfcore_original_terminal_Is_NATIVE_ALL_original_minimum_getters
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val)
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    let primitive := selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different
    let native := selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (terminalMarkDifferent state m node least different) (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices primitive
    let original : {a : (node.returnState state).carrier // primitive.val.val.val a none} := ⟨some source.val,source.property⟩
    (selfcoreOriginalTerminalIsNativeChainStart state loopless shape m marks node least depth frame parentRegion valid marked different).assignment (native.forward original)=
      selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source := by
  change selfcoreOriginalTerminalIsSourceAssignment state loopless shape m marks node least depth frame parentRegion valid marked different
    ((selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (terminalMarkDifferent state m node least different) (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices
      (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)).backward
      ((selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (terminalMarkDifferent state m node least different) (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices
      (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)).forward ⟨some source.val,source.property⟩))=_
  rw [LabelIso.left_inverse]
  rfl

theorem selfcore_original_terminal_Is_NATIVE_mark_not_entry
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    (selfcoreOriginalTerminalIsNativeChainStart state loopless shape m marks node least depth frame parentRegion valid marked different).mark≠
      (selfcoreOriginalTerminalIsNativeChainStart state loopless shape m marks node least depth frame parentRegion valid marked different).point := by
  intro same
  have physical := congrArg Subtype.val same
  change (some ⟨m,least.2.1⟩ : Option {v : state.carrier // node.region v})=some node.entry at physical
  exact different (congrArg Subtype.val (Option.some.inj physical))

end
end ReducibleFlow.Formal

