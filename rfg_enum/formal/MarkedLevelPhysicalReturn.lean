module
public import MarkedLevelHierarchyNodes

@[expose] public section

/-! The actual return-level quotient satisfies the original physical
return interface: fresh singleton, sole exit to entry, and a strong graph
on the actual surviving carrier after deleting that return. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_level_return_fresh_fiber (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (v : (block.returnState state).carrier) :
    markedLevelLabel (block.returnState state) v = markedLevelLabel (block.returnState state) none ↔ v = none := by
  constructor
  · intro same
    have scc := sameSCC_symm (component_eq_iff.mp same)
    exact deleted_sink_reach_eq (return_deleted_header_sink block.entry) scc.1
  · intro same; exact congrArg (markedLevelLabel (block.returnState state)) same

theorem marked_level_return_header_different (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    markedLevelLabel (block.returnState state) (block.returnState state).header ≠
      markedLevelLabel (block.returnState state) none := by
  intro same
  have impossible := (marked_level_return_fresh_fiber state block _).mp same
  cases impossible

theorem marked_level_return_sole_exit (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state)) :
    markedLevelRelation (block.returnState state) (markedLevelLabel (block.returnState state) none) q ↔
      q = markedLevelLabel (block.returnState state) (block.returnState state).header := by
  let child := block.returnState state
  constructor
  · rintro ⟨_, a, b, source, target, edge⟩
    have oldSource := (marked_level_return_fresh_fiber state block a).mp source
    rw [oldSource] at edge
    have oldTarget : b = child.header := by
      cases b with
      | none => exact False.elim edge
      | some b => exact congrArg some edge
    exact target.symm.trans (congrArg (markedLevelLabel child) oldTarget)
  · intro same
    subst q
    exact ⟨Ne.symm (marked_level_return_header_different state block), none, child.header, rfl, rfl, rfl⟩

theorem marked_level_return_survivors_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    Strong (inducedRelation (markedLevelRelation (block.returnState state))
      (fun q => q ≠ markedLevelLabel (block.returnState state) none)) := by
  let child := block.returnState state
  intro q r
  have oldRepresentative : ∀ a : {q : MarkedLevelVertex child // q ≠ markedLevelLabel child none},
      ∃ x : {v // block.region v}, markedLevelLabel child (some x) = a.val := by
    intro a
    have member := (marked_level_entry_spec child a.val).1
    cases old : markedLevelEntry child a.val with
    | none => exact False.elim (a.property (member.symm.trans (congrArg (markedLevelLabel child) old)))
    | some x => exact ⟨x, old ▸ member⟩
  obtain ⟨a, aq⟩ := oldRepresentative q
  obtain ⟨b, br⟩ := oldRepresentative r
  have path := block.strong a.val b.val a.property b.property
  have projected : Reach (inside (markedLevelRelation child) (fun v => v ≠ markedLevelLabel child none))
      (markedLevelLabel child (some a)) (markedLevelLabel child (some b)) := by
    rw [← return_vertex_some block.region a, ← return_vertex_some block.region b]
    apply reach_map_skipping (fun v : state.carrier => markedLevelLabel child (returnVertex block.region v)) ?_ path
    intro x y edge
    have xIn := edge.1
    have yIn := edge.2.1
    rw [return_vertex_some block.region ⟨x, xIn⟩, return_vertex_some block.region ⟨y, yIn⟩]
    by_cases same : markedLevelLabel child (some ⟨x, xIn⟩) = markedLevelLabel child (some ⟨y, yIn⟩)
    · exact Or.inl same
    · refine Or.inr ⟨?_, ?_, same, some ⟨x, xIn⟩, some ⟨y, yIn⟩, rfl, rfl, edge.2.2⟩
      · intro eq; have impossible := (marked_level_return_fresh_fiber state block _).mp eq; cases impossible
      · intro eq; have impossible := (marked_level_return_fresh_fiber state block _).mp eq; cases impossible
  rw [aq, br] at projected
  exact (reach_induced_iff q r).mpr projected

end ReducibleFlow.Formal

