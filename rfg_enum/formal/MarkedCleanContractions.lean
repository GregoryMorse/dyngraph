module
public import MarkedBlockValidity

@[expose] public section

/-! Finite sequences of actual clean strong common-entry contractions.
Each new graph/root/mark set is computed from its predecessor; output
strongness and h-validity are derived. Joint mark validity is never a
state-field assumption. Canonical maximal-core selection/fiber counting
remain separate obligations, not consequences of this trace theorem. -/
namespace ReducibleFlow.Formal

universe u

structure MarkedStrongState where
  carrier : Type u
  vertices : FiniteListing carrier
  relation : carrier → carrier → Prop
  header : carrier
  marks : carrier → Prop
  strong : Strong relation
  headerValid : T1T2Collapse relation header

structure MarkedCleanBlock (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  outsideHeader : ¬ region state.header
  commonEntry : ∀ a d, ¬ region a → region d → state.relation a d → d = entry.val
  strong : ∀ a d, region a → region d → Reach (inside state.relation region) a d
  clean : ∀ a, region a → ¬ state.marks a

def MarkedStrongState.AllMarksValid (state : MarkedStrongState.{u}) : Prop :=
  ∀ x, state.marks x → T1T2Collapse state.relation x

theorem marked_clean_quotient_strong (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state) :
    Strong (blockRelation state.relation block.region) := by
  intro a d
  obtain ⟨x, first⟩ := block_vertex_onto ⟨block.entry.val, block.entry.property⟩ a
  obtain ⟨y, second⟩ := block_vertex_onto ⟨block.entry.val, block.entry.property⟩ d
  rw [← first, ← second]
  exact quotient_reach_projection (state.strong x y)

noncomputable def MarkedCleanBlock.collapse (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state) : MarkedStrongState.{u} where
  carrier := Option {v // ¬ block.region v}
  vertices := optionListing (subtypeListing state.vertices (fun v => ¬ block.region v))
  relation := blockRelation state.relation block.region
  header := blockVertex block.region state.header
  marks := MarkedBlockQuotientRoots block.region state.marks
  strong := marked_clean_quotient_strong state block
  headerValid := strong_block_quotient_reducible state.vertices.elements state.vertices.complete
    ⟨block.entry.val, block.entry.property⟩ block.strong (state.strong state.header) state.headerValid

theorem marked_clean_collapse_joint_iff (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state) :
    state.AllMarksValid ↔ (block.collapse state).AllMarksValid :=
  marked_clean_block_quotient_iff state.vertices block.entry state.header state.marks block.commonEntry
    state.strong block.strong block.outsideHeader state.headerValid block.clean

/-- Every mark survives at its original physical vertex, outside the
contracted region. The new collapsed point never becomes a mark. -/
theorem marked_clean_collapse_mark_outside (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state)
    (x : state.carrier) (marked : state.marks x) : ¬ block.region x :=
  fun member => block.clean x member marked

theorem marked_clean_collapse_new_point_unmarked (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state) :
    ¬ (block.collapse state).marks none := by
  rintro ⟨x, marked, collapsed⟩
  exact block.clean x (block_vertex_none.mp collapsed) marked

theorem marked_clean_collapse_old_mark_iff (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state)
    (x : {v // ¬ block.region v}) : (block.collapse state).marks (some x) ↔ state.marks x.val := by
  constructor
  · rintro ⟨y, marked, same⟩
    exact (block_vertex_eq_some.mp same) ▸ marked
  · intro marked
    exact ⟨x.val, marked, block_vertex_some block.region x⟩

inductive MarkedCleanContractionTrace : MarkedStrongState.{u} → MarkedStrongState.{u} → Prop where
  | done (state : MarkedStrongState.{u}) : MarkedCleanContractionTrace state state
  | step (state : MarkedStrongState.{u}) (block : MarkedCleanBlock state) (last : MarkedStrongState.{u})
      (remaining : MarkedCleanContractionTrace (block.collapse state) last) : MarkedCleanContractionTrace state last

theorem marked_clean_contraction_trace_joint_iff {first last : MarkedStrongState.{u}}
    (trace : MarkedCleanContractionTrace first last) : first.AllMarksValid ↔ last.AllMarksValid := by
  induction trace with
  | done state => rfl
  | step state block last remaining ih => exact (marked_clean_collapse_joint_iff state block).trans ih

/-- Actual hierarchy blocks instantiate the contraction data. The local
entry/strongness certificate is DERIVED from the original h-validity. -/
noncomputable def markedHierarchyCleanBlock (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (b : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S b)
    (outside : ¬ S state.header) (clean : ∀ x, S x → ¬ state.marks x) : MarkedCleanBlock state := by
  have base := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have block := descent_hierarchy base descent
  exact ⟨S, ⟨b, hierarchy_root_in block⟩, outside, entry_from_child block,
    descent_strong (fun a d _ _ => by simpa only [inside_true_eq] using state.strong a d) descent, clean⟩

theorem actual_clean_hierarchy_block_joint_iff (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (b : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S b)
    (outside : ¬ S state.header) (clean : ∀ x, S x → ¬ state.marks x) :
    state.AllMarksValid ↔ ((markedHierarchyCleanBlock state S b descent outside clean).collapse state).AllMarksValid :=
  marked_clean_collapse_joint_iff state _

end ReducibleFlow.Formal

