module
public import SelfcoreTowerFixedExitBijection
public import SelfcoreActualMinimumHistogram

@[expose] public section

/-! Canonical original level cells construct the independent return frame.
Support, return coverage and row eligibility follow from physical arcs. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def selfcoreActualTowerReturnGraph (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (q : MarkedLevelVertex state) : SelfcoreTowerReturnGraph
      (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ := by
  let S := fun a => markedLevelLabel state a=q
  let entry : {a // S a} := ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩
  have inner : ∀ a b,S a → S b → Reach (inside state.relation S) a b := by
    intro a b atA atB
    have path := (marked_level_partition state).fibers a b (atA.trans atB.symm)
    change markedLevelLabel state a=q at atA
    simpa only [atA] using path
  have outside : ∃ a,¬ S a := by
    by_cases same : q=first
    · refine ⟨markedLevelEntry state second,?_⟩
      change markedLevelLabel state (markedLevelEntry state second)≠q
      rw [(marked_level_entry_spec state second).1,same]
      exact Ne.symm different
    · refine ⟨markedLevelEntry state first,?_⟩
      change markedLevelLabel state (markedLevelEntry state first)≠q
      rw [(marked_level_entry_spec state first).1]
      exact Ne.symm same
  let outsidePoint := Classical.choose outside
  have outside := Classical.choose_spec outside
  have strong : Strong (returnRelation state.relation S entry) := by
    intro a b
    cases a with
    | none => exact return_flow_from_return inner b
    | some a => exact return_flow state.strong inner outside b
  have noLoops : Loopless (returnRelation state.relation S entry) := by
    intro a
    cases a with
    | none => exact id
    | some a => exact loopless a.val
  have valid : T1T2Collapse (returnRelation state.relation S entry) (some entry) :=
    (finite_collapse_iff_hu (returnVertices S state.vertices.elements)
      (return_vertices_complete S state.vertices.elements state.vertices.complete)
      (strong (some entry))).mpr (return_header_hu ((marked_level_partition state).localHU q))
  refine ⟨⟨returnRelation state.relation S entry,strong,noLoops,valid⟩,?_,?_⟩
  · intro a b
    exact (reach_induced_iff a b).mpr (inner a.val b.val a.property b.property)
  · intro a; exact Iff.rfl

noncomputable def selfcoreActualTowerReturnFrame (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) : SelfcoreTowerExitFrame
      (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state)
      (fun q => (marked_level_entry_spec state q).1) ret where
  returns := selfcoreActualTowerReturnGraph state loopless first second different
  above := fun _ a => MarkedTowerAboveExit state loopless ret a.val
  aboveReturn := by
    intro q a above
    obtain ⟨r,returned,outgoing⟩ := above
    exact (marked_tower_child_exit_iff state loopless q a.val a.property).mp ⟨r,outgoing⟩
  aboveSupported := by
    intro q a above
    obtain ⟨r,returned,outgoing⟩ := above
    have support := (markedTowerLevelData state loopless).outgoing_supported a.val r outgoing
    rw [a.property] at support
    exact ⟨r,returned,support⟩
  returnCovered := by
    intro q r returned arc
    obtain ⟨a,member,outgoing⟩ := (markedTowerLevelData state loopless).outgoing_covered q r arc
    exact ⟨⟨a,member⟩,r,returned,outgoing⟩

noncomputable def selfcoreActualTowerFixedSources (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :
    SelfcoreTowerFixedExitSources (selfcoreActualTowerReturnFrame state loopless first second different ret) where
  outgoing := fun _ a r => (markedTowerLevelData state loopless).outgoing a.val r
  supported := by
    intro q a r outgoing
    have support := (markedTowerLevelData state loopless).outgoing_supported a.val r outgoing
    rw [a.property] at support
    exact support
  covered := by
    intro q r arc
    obtain ⟨a,member,outgoing⟩ := (markedTowerLevelData state loopless).outgoing_covered q r arc
    exact ⟨⟨a,member⟩,outgoing⟩
  returned := by
    intro q a r returned
    change (markedTowerLevelData state loopless).outgoing a.val r ↔
      ∃ s,ret=some s ∧ (markedTowerLevelData state loopless).outgoing a.val s
    constructor
    · intro edge; exact ⟨r,returned,edge⟩
    · rintro ⟨s,same,edge⟩
      have equal := Option.some.inj (same.symm.trans returned)
      exact equal ▸ edge
  eligible := by
    intro q a
    exact marked_tower_child_exit_iff state loopless q a.val a.property

theorem selfcore_actual_tower_matrix_decodes_ALL_original_outgoing
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state)
    (a : SelfcoreTowerCell (markedLevelLabel state) q) (r : MarkedLevelVertex state) :
    selfcoreTowerDecodedExit (selfcoreActualTowerReturnFrame state loopless first second different ret)
      (selfcoreTowerFixedSourcesToMatrices _ (selfcoreActualTowerFixedSources state loopless first second different ret)) q a r ↔
      (markedTowerLevelData state loopless).outgoing a.val r := by
  have inverse := selfcore_tower_fixed_source_data_roundtrip
    (selfcoreActualTowerReturnFrame state loopless first second different ret)
    (selfcoreActualTowerFixedSources state loopless first second different ret)
  have cells := congrArg (fun source => source.outgoing q a r) inverse
  exact Iff.of_eq cells

noncomputable def selfcoreActualTowerMatrixInflationData (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :=
  selfcoreTowerReturnChoicesToInflationData state.vertices (fun q => (marked_level_entry_spec state q).1)
    (selfcoreTowerExitMatricesToReturnChoices (selfcoreActualTowerReturnFrame state loopless first second different ret)
      (selfcoreTowerFixedSourcesToMatrices _ (selfcoreActualTowerFixedSources state loopless first second different ret)))

theorem selfcore_actual_tower_matrix_ALL_original_data_recovered
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :
    selfcoreActualTowerMatrixInflationData state loopless first second different ret=markedTowerLevelData state loopless := by
  apply single_entry_inflation_data_ext
  · funext a b
    apply propext
    change (∃ q,∃ atA : markedLevelLabel state a=q,∃ atB : markedLevelLabel state b=q,state.relation a b) ↔
      markedLevelLabel state a=markedLevelLabel state b ∧ state.relation a b
    exact ⟨fun ⟨q,atA,atB,edge⟩ => ⟨atA.trans atB.symm,edge⟩,
      fun ⟨same,edge⟩ => ⟨markedLevelLabel state a,rfl,same.symm,edge⟩⟩
  · funext a r
    apply propext
    exact (selfcore_tower_matrix_choices_outgoing_cell_exact
      (selfcoreActualTowerReturnFrame state loopless first second different ret)
      (selfcoreTowerFixedSourcesToMatrices _ (selfcoreActualTowerFixedSources state loopless first second different ret))
      (markedLevelLabel state a) ⟨a,rfl⟩ r).trans
        (selfcore_actual_tower_matrix_decodes_ALL_original_outgoing state loopless first second different ret
          (markedLevelLabel state a) ⟨a,rfl⟩ r)

theorem selfcore_actual_tower_matrix_WHOLE_original_graph_recovered
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :
    singleEntryInflationRelation (selfcoreActualTowerMatrixInflationData state loopless first second different ret)=state.relation := by
  rw [selfcore_actual_tower_matrix_ALL_original_data_recovered,marked_tower_original_relation_recovered]

end ReducibleFlow.Formal

