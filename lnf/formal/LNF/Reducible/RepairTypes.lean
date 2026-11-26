module

public import LNF.Reducible.RepairDemotion

public section

/-! Exact source commit types, and affected-header agreement with the full static oracle.
The result does not assume correct current bodies or forest reconstruction. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem applyCommitRecord_type_exact (overlay : Overlay V) (record : Option V × List V)
    (state : MaintainedState V) (head : V) :
    (applyCommitRecord overlay record state).types head =
      if record.1 = some head then .reducible else state.types head := by
  by_cases recorded : record.1 = some head
  · rw [if_pos recorded]
    unfold applyCommitRecord
    rw [recorded]
    exact promoteHeader_type_at state head
  · rw [if_neg recorded]
    exact applyCommitRecord_type_frame overlay record state head recorded

theorem applyCommitRecords_type_exact (overlay : Overlay V) (records : List (Option V × List V))
    (state : MaintainedState V) (head : V) :
    (applyCommitRecords overlay records state).types head =
      if records.any (fun record => decide (record.1 = some head)) then .reducible else state.types head := by
  induction records generalizing state with
  | nil => rfl
  | cons record rest ih =>
    change (applyCommitRecords overlay rest (applyCommitRecord overlay record state)).types head = _
    rw [ih, applyCommitRecord_type_exact]
    cases later : rest.any (fun record => decide (record.1 = some head)) <;>
      by_cases same : record.1 = some head <;> simp [List.any_cons, later, same]

theorem applyDemotions_type_exact (selfEdge : V → Bool) (demotes : List V) (state : MaintainedState V) (head : V) :
    (applyDemotions selfEdge demotes state).types head =
      if head ∈ demotes then (if selfEdge head then .self else .nonheader) else state.types head := by
  induction demotes generalizing state with
  | nil => simp [applyDemotions]
  | cons other rest ih =>
    change (applyDemotions selfEdge rest (demoteHeader state other (selfEdge other))).types head = _
    rw [ih]
    by_cases later : head ∈ rest
    · simp only [if_pos later, if_pos (List.mem_cons_of_mem other later)]
    · rw [if_neg later]
      by_cases same : head = other
      · subst other
        simp [demoteHeader, setType]
      · have absent : head ∉ other :: rest := fun included => (List.mem_cons.mp included).elim same later
        rw [if_neg absent]
        exact demoteHeader_type_frame state other head (selfEdge other) same

/-- Exact pointwise types after the source's promotion and demotion order. -/
theorem commitOverlay_types_exact (overlay : Overlay V) (demotes : List V) (selfEdge : V → Bool)
    (state : MaintainedState V) (head : V) :
    (commitOverlay overlay demotes selfEdge state).types head =
      if head ∈ demotes then (if selfEdge head then .self else .nonheader)
      else if recordedHeader overlay head then .reducible else state.types head := by
  unfold commitOverlay
  rw [applyDemotions_type_exact, applyCommitRecords_type_exact]
  rfl

/-- A maintained loop containing a proper member is an old reducible header. -/
theorem maintained_member_header_reducible (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    {head member : V} (included : TransitiveMembers state.headers head member) : state.types head = .reducible := by
  obtain ⟨oracle, executed, headers, types⟩ := forest
  rw [headers] at included
  rw [types]
  induction included with
  | @direct v link =>
    have present := (collapse_direct_members_exact I registered unique executed head v).mpr link
    apply (collapse_type_invariant I registered unique executed).reducibleExact head |>.mpr
    intro empty
    rw [empty] at present
    exact List.not_mem_nil present
  | inner _ _ ih => exact ih

/-- Every computed affected header was reducible in the primitive old R1 state. -/
theorem maintained_affected_header_reducible (old current : CollapseInputs V)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (head : V)
    (affected : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old registered unique state forest) state.types old.vertices moved) :
    state.types head = .reducible := by
  let strict := maintained_strict_headers old registered unique state forest
  obtain ⟨origin, _, selected⟩ := (affectedSet_mem old.jungle current.jungle state.headers strict
    state.types old.vertices moved registered head).mp affected
  rcases selected with ⟨reducible, same⟩ | chain
  · rw [same]
    exact reducible
  · cases link : state.headers origin with
    | none => rw [link, affectedChain_none] at chain; exact False.elim (List.not_mem_nil chain)
    | some first =>
      rw [link] at chain
      have earlier := affectedChain_members old.jungle current.jungle state.headers strict origin first head chain
      have history := Reach.tail earlier link
      have order := header_reach_pre old.jungle state.headers (fun p v edge => strict v p edge) earlier
      have lower := strict origin first link
      have different : head ≠ origin := by intro same; subst head; omega
      exact maintained_member_header_reducible old registered unique state forest
        ((header_members_iff_transitive old.jungle state.headers (fun p v edge => strict v p edge) head origin).mp ⟨different, history⟩)


omit [DecidableEq V] in
/-- A nontrivial finite walk has an incoming step from a distinct predecessor. -/
theorem reach_last_distinct_edge (edge : V → V → Prop) {source target : V}
    (walk : Reach edge source target) (different : source ≠ target) :
    ∃ predecessor, predecessor ≠ target ∧ edge predecessor target := by
  classical
  induction walk with
  | refl => exact False.elim (different rfl)
  | @tail previous target _ step ih =>
    by_cases same : previous = target
    · subst target
      exact ih different
    · exact ⟨previous, same, step⟩

theorem natural_member_has_back (I : CollapseInputs V) {head member : V}
    (natural : NaturalMembers I head member) :
    ∃ source, I.edge source head = true ∧ staticBack I source head = true := by
  obtain ⟨source, different, step⟩ := reach_last_distinct_edge _ natural.2.2 natural.1
  exact ⟨source, step.2.2, (staticBack_iff I source head).mpr ⟨different, step.1⟩⟩

/-- Full static reducible types are characterized by actual live non-self back edges. -/
theorem collapse_reducible_type_iff_back (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oracle : CollapseState V} (executed : collapse I = some oracle) (head : V) :
    oracle.types head = .reducible ↔ ∃ source, I.edge source head = true ∧ staticBack I source head = true := by
  constructor
  · intro reducible
    have nonempty := (collapse_type_invariant I registered unique executed).reducibleExact head |>.mp reducible
    cases body : oracle.bodies head with
    | nil => exact False.elim (nonempty body)
    | cons member rest =>
      have included : member ∈ oracle.bodies head := by rw [body]; exact List.mem_cons_self
      have link := (collapse_direct_members_exact I registered unique executed head member).mp included
      exact natural_member_has_back I (collapse_members_return I valid registered unique executed (TransitiveMembers.direct link))
  · rintro ⟨source, edge, back⟩
    have classified := (staticBack_iff I source head).mp back
    have natural : NaturalMembers I head source :=
      ⟨classified.1, classified.2, reach_edge ⟨classified.2, ancestor_refl I.jungle head, edge⟩⟩
    exact maintained_member_header_reducible I registered unique (maintainedOfCollapse I.vertices oracle)
      ⟨oracle, executed, rfl, rfl⟩ (natural_members_captured I registered unique executed natural)

/-- Every affected header's committed type is current REDUCIBLE, SELF or NONE exactly as its live edges require. -/
theorem rehangRepair_affected_commit_type (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (affected : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    (committed.types head = .reducible ↔ ∃ source, current.edge source head = true ∧ staticBack current source head = true) ∧
    (¬ (∃ source, current.edge source head = true ∧ staticBack current source head = true) →
      committed.types head = if current.edge head head then .self else .nonheader) := by
  dsimp only
  have oldReducible := maintained_affected_header_reducible old current oldRegistered oldUnique state forest moved head affected
  have recorded := rehangRepair_affected_recorded_iff_back old current oldRegistered oldUnique registered state forest moved region parents success head affected
  have demoted := rehangRepair_demotions_back_exact old current oldRegistered oldUnique registered state forest moved region parents success head
  classical
  by_cases back : ∃ source, current.edge source head = true ∧ staticBack current source head = true
  · have written := recorded.mpr back
    have notDemoted : head ∉ result.demotions := fun included => (demoted.mp included).2.2 back
    rw [commitOverlay_types_exact, if_neg notDemoted, written]
    simp only [if_true]
    exact ⟨⟨fun _ => back, fun _ => True.intro⟩, fun absent => False.elim (absent back)⟩
  · have removed : head ∈ result.demotions := demoted.mpr ⟨affected, oldReducible, back⟩
    rw [commitOverlay_types_exact, if_pos removed]
    constructor
    · cases current.edge head head <;> simp [back]
    · exact fun _ => rfl

/-- HU derives the complete current static run; its affected-header types equal the actual repair commit. -/
theorem rehangRepair_affected_oracle_types (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ oracle, collapse current = some oracle ∧ ∀ head,
      head ∈ affectedSet old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved →
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types head = oracle.types head := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have accepted := (j_reducible_iff_augmented_hu current valid registered unique).mpr reducible
  obtain ⟨oracle, executed⟩ := accepted
  refine ⟨oracle, executed, ?_⟩
  intro head affected
  have repaired := rehangRepair_affected_commit_type old current oldRegistered oldUnique registered state forest moved region parents success head affected
  have staticTypes := collapse_reducible_type_iff_back current valid registered unique executed head
  classical
  by_cases back : ∃ source, current.edge source head = true ∧ staticBack current source head = true
  · exact (repaired.1.mpr back).trans (staticTypes.mpr back).symm
  · have empty : oracle.bodies head = [] := by
      by_cases absent : oracle.bodies head = []
      · exact absent
      · exact False.elim (back (staticTypes.mp ((collapse_type_invariant current registered unique executed).reducibleExact head |>.mpr absent)))
    rw [repaired.2 back, collapse_types_exact current registered unique executed head, empty]
    rfl

end LNF.Reducible
