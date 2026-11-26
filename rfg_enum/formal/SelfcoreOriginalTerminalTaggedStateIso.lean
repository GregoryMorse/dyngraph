module
public import SelfcoreOriginalCanonicalPhysicalStates

@[expose] public section

/-! Both actual complete-frame terminal alphabets bind to the original
physical tagged state. All minimum assignments come from original arcs. -/
namespace ReducibleFlow.Formal
open Classical
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (region : frame.region depth=node.region)

noncomputable def selfcoreOriginalTerminalCompleteFSGraphIso :
    GraphIso (node.returnState state).relation
      (selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region).returned.graph.val where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := by
    intro a b
    have entire := selfcore_original_terminal_FS_ENTIRE_actual_return_relation state loopless shape m marks node least
    exact Iff.of_eq (congrFun (congrFun entire a) b).symm

noncomputable def selfcoreOriginalTerminalCompleteFSTaggedIso (atEntry : m=node.entry.val) :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodePhysicalChainState state loopless node frame depth (by omega) region ⟨m,least.2.1⟩)
      (selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region) := by
  let graph := selfcoreOriginalTerminalCompleteFSGraphIso state loopless shape m marks node least frame region
  refine ⟨graph,rfl,rfl,?_,?_⟩
  · exact congrArg some (Subtype.ext atEntry)
  · intro a
    have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph rfl a
    have same : ((selfcoreReturnIsoShooterLabels graph rfl).forward a).val=a.val := Option.some.inj coordinates.symm
    have row : (selfcoreReturnIsoShooterLabels graph rfl).forward a=a := Subtype.ext same
    exact congrArg (selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region).assignment row

noncomputable def selfcoreOriginalTerminalCompleteIsGraphIso
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    GraphIso (node.returnState state).relation
      (selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked different).returned.graph.val :=
  selfcoreOriginalTerminalIsNativeGraphIso state loopless shape m marks node least valid marked different

noncomputable def selfcoreOriginalTerminalCompleteIsTaggedIso
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodePhysicalChainState state loopless node frame depth (by omega) region ⟨m,least.2.1⟩)
      (selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked different) := by
  let graph := selfcoreOriginalTerminalCompleteIsGraphIso state loopless shape m marks node least frame region valid marked different
  have fresh : graph.forward none=none := selfcore_original_terminal_Is_NATIVE_fresh_coordinate state loopless shape m marks node least valid marked different
  refine ⟨graph,fresh,?_,?_,?_⟩
  · change levelReturnEncode (none : (node.returnState state).carrier) (some node.entry)=_
    exact level_return_encode_survivor none ⟨some node.entry,by intro same; cases same⟩
  · change levelReturnEncode (none : (node.returnState state).carrier) (some ⟨m,least.2.1⟩)=_
    exact level_return_encode_survivor none ⟨some (⟨m,least.2.1⟩ : {v : state.carrier // node.region v}),by intro same; cases same⟩
  · intro a
    let primitive := selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different
    let native := selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (by intro same; exact different (congrArg Subtype.val (Option.some.inj same)))
      (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices primitive
    let original : {v : (node.returnState state).carrier // primitive.val.val.val v none} := ⟨some a.val,a.property⟩
    have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
    have literal : graph.forward (some a.val)=some (native.forward original).val := by
      change levelReturnEncode (none : (node.returnState state).carrier) (some a.val)=_
      exact level_return_encode_survivor none (native.forward original).val
    have row : (selfcoreReturnIsoShooterLabels graph fresh).forward a=native.forward original :=
      Subtype.ext (Option.some.inj (coordinates.symm.trans literal))
    apply (congrArg (selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked different).assignment row).trans
    exact selfcore_original_terminal_complete_Is_ALL_minimum_getters state loopless shape m marks node least frame region valid marked different a

noncomputable def selfcoreOriginalTerminalCompleteNativeSeed
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    SelfcoreNativeChainState depth :=
  if atEntry : m=node.entry.val then
    selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region
  else selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked atEntry

noncomputable def selfcoreOriginalTerminalCompleteNativeSeedIso
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    SelfcoreNativeChainStateIso (selfcoreOriginalNodePhysicalChainState state loopless node frame depth (by omega) region ⟨m,least.2.1⟩) (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked) := by
  unfold selfcoreOriginalTerminalCompleteNativeSeed
  split
  · exact selfcoreOriginalTerminalCompleteFSTaggedIso state loopless shape m marks node least frame region (by assumption)
  · exact selfcoreOriginalTerminalCompleteIsTaggedIso state loopless shape m marks node least frame region valid marked (by assumption)

theorem selfcore_original_terminal_complete_actual_seed_ALL_edges
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) (a b) :
    (node.returnState state).relation a b ↔ (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked).returned.graph.val
      ((selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.forward a) ((selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.forward b) :=
  (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.edge_iff a b

theorem selfcore_original_terminal_complete_actual_seed_root_mark_fresh
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.forward none=none ∧
    (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.forward (some node.entry)=some (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked).point ∧
    (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph.forward (some (⟨m,least.2.1⟩ : {a : state.carrier // node.region a}))=some (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked).mark :=
  ⟨(selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).fresh,(selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).root,(selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).mark⟩

theorem selfcore_original_terminal_complete_actual_seed_ALL_minimum_getters
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked).assignment ((selfcoreReturnIsoShooterLabels (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).graph (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).fresh).forward source)=
      selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region source :=
  (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked).minimum source

end
end ReducibleFlow.Formal

