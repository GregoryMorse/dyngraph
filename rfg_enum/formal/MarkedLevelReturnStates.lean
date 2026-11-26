module
public import MarkedCleanContractions
public import SubsetCounting
public import InjectionCounting

@[expose] public section

/-! Actual return states for the marked level recursion. Entry marks stop
at the quotient; only proper interior marks enter the child return graph.
Strongness, header validity and both directions are derived from peel. -/
namespace ReducibleFlow.Formal
universe u

structure MarkedPeelBlock (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  outsideHeader : ¬ region state.header
  commonEntry : ∀ a d, ¬ region a → region d → state.relation a d → d = entry.val
  strong : ∀ a d, region a → region d → Reach (inside state.relation region) a d
  escape : ∀ a d, region a → ¬ region d → state.relation a d →
    ∀ xs, Path state.relation d xs entry.val → state.header ∈ xs ++ [entry.val]

noncomputable def markedTopPeelBlock (state : MarkedStrongState.{u})
    (t : state.carrier) (different : t ≠ state.header) : MarkedPeelBlock state := by
  let witness := top_block_peel state.vertices.elements state.vertices.complete
    state.strong state.headerValid different
  let b := Classical.choose witness
  have entry := (Classical.choose_spec witness).1
  exact ⟨DeletedSCC state.relation state.header t, b, (fun member => member.1 rfl),
    entry, (fun _ _ first second => deleted_scc_strong first second),
    (fun _ _ first second edge _ path => (top_block_escape entry b.property first second edge path).2)⟩

theorem marked_peel_return_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    Strong (returnRelation state.relation block.region block.entry) := by
  intro a d
  cases a with
  | none => exact return_flow_from_return block.strong d
  | some a => exact return_flow state.strong block.strong block.outsideHeader d

noncomputable def MarkedPeelBlock.returnState (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) : MarkedStrongState.{u} where
  carrier := Option {v // block.region v}
  vertices := optionListing (subtypeListing state.vertices block.region)
  relation := returnRelation state.relation block.region block.entry
  header := some block.entry
  marks := fun q => match q with
    | none => False
    | some x => state.marks x.val ∧ x ≠ block.entry
  strong := marked_peel_return_strong state block
  headerValid := (return_base_reducible state.vertices.elements state.vertices.complete
    block.commonEntry state.strong block.strong block.outsideHeader state.headerValid).1

noncomputable def MarkedPeelBlock.quotientState (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) : MarkedStrongState.{u} where
  carrier := Option {v // ¬ block.region v}
  vertices := optionListing (subtypeListing state.vertices (fun v => ¬ block.region v))
  relation := blockRelation state.relation block.region
  header := blockVertex block.region state.header
  marks := MarkedBlockQuotientRoots block.region state.marks
  strong := by
    intro a d
    obtain ⟨x, first⟩ := block_vertex_onto ⟨block.entry.val, block.entry.property⟩ a
    obtain ⟨y, second⟩ := block_vertex_onto ⟨block.entry.val, block.entry.property⟩ d
    rw [← first, ← second]
    exact quotient_reach_projection (state.strong x y)
  headerValid := strong_block_quotient_reducible state.vertices.elements state.vertices.complete
    ⟨block.entry.val, block.entry.property⟩ block.strong (state.strong state.header) state.headerValid

theorem marked_level_peel_states_iff (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    state.AllMarksValid ↔ (block.quotientState state).AllMarksValid ∧
      (block.returnState state).AllMarksValid := by
  have peel := marked_common_entry_peel_iff state.vertices block.entry state.header state.marks
    block.commonEntry state.strong block.strong block.outsideHeader state.headerValid block.escape
  constructor
  · intro valid
    obtain ⟨outer, inner⟩ := peel.mp valid
    refine ⟨outer, ?_⟩
    intro q marked
    cases q with
    | none => exact False.elim marked
    | some x => exact inner x marked.1 marked.2
  · rintro ⟨outer, inner⟩
    exact peel.mpr ⟨outer, fun x marked different => inner (some x) ⟨marked, different⟩⟩

theorem marked_return_entry_and_fresh_unmarked (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) :
    ¬ (block.returnState state).marks (some block.entry) ∧
      ¬ (block.returnState state).marks none :=
  ⟨fun marked => marked.2 rfl, id⟩

theorem marked_return_fresh_deleted_sink (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) :
    ∀ q, ¬ deleteVertex (block.returnState state).relation
      (block.returnState state).header none q := return_deleted_header_sink block.entry

end ReducibleFlow.Formal

