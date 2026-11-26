module
public import SelfcoreOriginalCanonicalNativeStep

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public def stepLevelCast (first second : SelfcoreLiteralMLevel) (same : first=second)
    (remaining : List SelfcoreLiteralMLevel) (inner : SelfcoreNativeChainState (remaining.length+2))
    (parent : SelfcoreNativeChainState (remaining.length+1))
    (step : (choice : selfcoreLiteralNativeChainChoice first remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance first remaining inner choice)) :
    (choice : selfcoreLiteralNativeChainChoice second remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance second remaining inner choice) := by
  cases same
  exact step
public theorem portPrivate_SelfcoreOriginalCanonicalCodeRecovery_nodeRegionExt (state : MarkedStrongState.{0})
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

public def partsCast {a b : Nat} (same : a=b) (state : SelfcoreNativeChainState a) : SelfcoreNativeChainState b :=
  same ▸ state

public def partsIsoCast {a b : Nat} (same : a=b) {first second : SelfcoreNativeChainState a}
    (iso : SelfcoreNativeChainStateIso first second) :
    SelfcoreNativeChainStateIso (partsCast same first) (partsCast same second) := by
  cases same
  exact iso

public def sourceCast {parts : Nat} (first second target : SelfcoreNativeChainState parts)
    (same : first=second) (iso : SelfcoreNativeChainStateIso first target) : SelfcoreNativeChainStateIso second target := by
  cases same
  exact iso

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

include least finalRegion in
public theorem markInside (i : Nat) (bounded : i≤depth) : frame.region i m :=
  tower_ancestor_frame_nested state frame i depth bounded (by omega) m (finalRegion.symm ▸ least.2.1)

noncomputable def selfcoreOriginalCanonicalRecoveryPhysicalState (i : Nat) (positive : 0<i) (bounded : i≤depth) :
    SelfcoreNativeChainState i :=
  selfcoreOriginalCanonicalFrameState state loopless frame i positive bounded m
    (markInside state m terminal least frame finalRegion i bounded)

noncomputable def selfcoreOriginalCanonicalRecoveryStep
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner) :
    (choice : selfcoreLiteralNativeChainChoice
      (selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
        (remaining.length+1) (by omega) (by omega)) remaining inner) ×
      SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
          (remaining.length+1) (by omega) (by omega))
        (selfcoreLiteralNativeChainAdvance
          (selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
            (remaining.length+1) (by omega) (by omega)) remaining inner choice) := by
  let i := remaining.length+1
  let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  let next := selfcoreOriginalAncestorNode state frame (i+1) (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  let mark : {a : state.carrier // node.region a} := ⟨m,markInside state m terminal least frame finalRegion i (by dsimp only [i]; omega)⟩
  have member : markedLevelLabel (node.returnState state) (some mark)=q := rfl
  have childRegion := selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have nodeValid := selfcore_original_ancestor_ALL_actual_marked_validity state valid m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have singleton := selfcore_original_ancestor_ALL_other_cells_singleton state shape m marks terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have different := selfcore_original_ancestor_selected_child_proper state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have fat := selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have localLoopless : Loopless (node.returnState state).relation := by
    intro a edge
    cases a with
    | none => exact edge
    | some a => exact loopless a.val edge
  have exactNext : selfcoreOriginalCanonicalNextState state loopless node q fat next childRegion.symm remaining frame bounded
      childRegion.symm mark member=
    selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion (remaining.length+2) (by omega) bounded := by
    dsimp only [selfcoreOriginalCanonicalNextState,selfcoreOriginalCanonicalRecoveryPhysicalState,
      selfcoreOriginalCanonicalFrameState,selfcoreOriginalNodePhysicalChainState]
    have markEq : (selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next childRegion.symm).forward ⟨some mark,member⟩=
      (⟨m,markInside state m terminal least frame finalRegion (remaining.length+2) bounded⟩ : {a : state.carrier // next.region a}) := by
      apply Subtype.ext
      rfl
    rw [markEq]
  have childRecovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalNextState state loopless node q fat next childRegion.symm remaining frame bounded childRegion.symm mark member) inner :=
    exactNext.symm ▸ recovered
  exact selfcoreOriginalCanonicalNativeStep state loopless node nodeValid localLoopless q singleton different fat next childRegion.symm remaining
    frame bounded rfl childRegion.symm mark member inner childRecovered

noncomputable def selfcoreOriginalCanonicalRecoverLiteralCode :
    (levels : List SelfcoreLiteralMLevel) →
    (bounded : levels.length+1≤depth) →
    (support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega)) →
    (inner : SelfcoreNativeChainState (levels.length+1)) →
    SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (levels.length+1) (by omega) bounded) inner →
    (code : SelfcoreLiteralNativeChainCode levels inner) ×
      SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega) (by omega))
        (selfcoreLiteralNativeChainProduce levels inner code)
  | [],_bounded,_support,_inner,recovered => ⟨(),recovered⟩
  | level::remaining,bounded,support,inner,recovered => by
    have headEq : level=selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
        (remaining.length+1) (by omega) (by simp only [List.length_cons] at bounded; omega) := by
      have actual := support 0 (by simp)
      change level=selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
        (remaining.length+1) _ _ at actual
      exact actual
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion
      remaining bounded inner recovered
    let written := stepLevelCast _ level headEq.symm remaining inner _ step
    have tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
          (remaining.length-j) (by omega) (by simp only [List.length_cons] at bounded; omega) := by
      intro j before
      have next := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using next
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode remaining
      (by simp only [List.length_cons] at bounded; omega) tailSupport
      (selfcoreLiteralNativeChainAdvance level remaining inner written.fst) written.snd
    exact ⟨⟨written.fst,recursive.fst⟩,recursive.snd⟩
termination_by structural levels => levels

public theorem wholeArity :
    (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length+1=depth := by
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  omega

public theorem physicalPartsCast (i j : Nat) (same : i=j)
    (firstPositive : 0<i) (firstBound : i≤depth) (secondPositive : 0<j) (secondBound : j≤depth) :
    partsCast same (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion i firstPositive firstBound)=
      selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion j secondPositive secondBound := by
  cases same
  rfl

noncomputable def selfcoreOriginalCanonicalCompleteSeed :
    SelfcoreNativeChainState (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length.succ :=
  partsCast (wholeArity state valid m marked terminal least frame finalRegion).symm
    (selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks terminal least frame finalRegion
      (selfcore_original_terminal_actual_marked_validity state valid m marked terminal least frame finalRegion) marked)

noncomputable def selfcoreOriginalCanonicalCompleteSeedIso :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        ((selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length+1) (by omega)
        (by rw [wholeArity state valid m marked terminal least frame finalRegion]; omega))
      (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) := by
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  let physical := selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion depth positive (by omega)
  let terminalPhysical := selfcoreOriginalNodePhysicalChainState state loopless terminal frame depth (by omega) finalRegion ⟨m,least.2.1⟩
  let seed := selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks terminal least frame finalRegion
    (selfcore_original_terminal_actual_marked_validity state valid m marked terminal least frame finalRegion) marked
  have nodes := portPrivate_SelfcoreOriginalCanonicalCodeRecovery_nodeRegionExt state (selfcoreOriginalAncestorNode state frame depth positive (by omega)) terminal finalRegion
  have states : physical=terminalPhysical := by
    dsimp only [physical,terminalPhysical,selfcoreOriginalCanonicalRecoveryPhysicalState,selfcoreOriginalCanonicalFrameState]
    cases nodes
    rfl
  let terminalIso := selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks terminal least frame finalRegion
    (selfcore_original_terminal_actual_marked_validity state valid m marked terminal least frame finalRegion) marked
  let iso := sourceCast terminalPhysical physical seed states.symm terminalIso
  let arity := wholeArity state valid m marked terminal least frame finalRegion
  have castEq := physicalPartsCast state loopless m terminal least frame finalRegion depth
    ((selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length+1)
    arity.symm positive (by omega) (by omega) (by rw [arity]; omega)
  exact sourceCast _ _ _ castEq (partsIsoCast arity.symm iso)

noncomputable def selfcoreOriginalCanonicalCompleteCodeRecovery :
    (code : SelfcoreLiteralNativeChainCode
      (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
      (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion)) ×
    SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
        (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega))
      (selfcoreLiteralNativeChainProduce
        (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
        (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) code) := by
  let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have arity := wholeArity state valid m marked terminal least frame finalRegion
  have lengthBound : levels.length+1≤depth := by
    change (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length+1≤depth
    rw [arity]
    omega
  have support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) := by
    intro j before
    have bounded : j<depth-1 := by change j<_ at before; rw [count] at before; exact before
    have actual := selfcore_original_ancestor_NATIVE_M_list_ALL_exact_source_order state valid m marked terminal least frame finalRegion j bounded
    simpa only [levels,count] using actual
  exact selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
    levels (by rw [arity]; omega) support
    (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion)
    (selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalCanonicalCompleteLiteralCode :
    SelfcoreLiteralNativeChainCode (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) :=
  (selfcoreOriginalCanonicalCompleteCodeRecovery state loopless shape valid m marked marks terminal least frame finalRegion).fst

noncomputable def selfcoreOriginalCanonicalCompleteRecoveredIso :
    SelfcoreNativeChainStateIso (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)) (selfcoreLiteralNativeChainProduce (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)) :=
  (selfcoreOriginalCanonicalCompleteCodeRecovery state loopless shape valid m marked marks terminal least frame finalRegion).snd

theorem selfcore_original_canonical_COMPLETE_literal_code_ALL_actual_edges (a b) :
    (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).returned.graph.val a b ↔
      (selfcoreLiteralNativeChainProduce (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)).returned.graph.val ((selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward a) ((selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward b) :=
  (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.edge_iff a b

theorem selfcore_original_canonical_COMPLETE_literal_code_root_mark_fresh :
    (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward none=none ∧
    (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward (some (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).point)=some (selfcoreLiteralNativeChainProduce (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)).point ∧
    (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward (some (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).mark)=some (selfcoreLiteralNativeChainProduce (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)).mark :=
  ⟨(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).fresh,(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).root,(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).mark⟩

theorem selfcore_original_canonical_COMPLETE_literal_code_ALL_original_minimum_getters
    (source : {a : (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).carrier // (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).returned.graph.val (some a) none}) :
    (selfcoreLiteralNativeChainProduce (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion) (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)).assignment ((selfcoreReturnIsoShooterLabels (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).fresh).forward source)=
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).assignment source :=
  (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).minimum source

theorem selfcore_original_canonical_COMPLETE_literal_code_BOTH_graph_inverse_maps :
    (∀ a,(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.backward ((selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward a)=a) ∧
    (∀ b,(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward ((selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.backward b)=b) :=
  ⟨(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.left_inverse,(selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.right_inverse⟩

end
end ReducibleFlow.Formal

