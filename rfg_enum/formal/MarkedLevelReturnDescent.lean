module
public import MarkedLevelReturnStates
public import FiniteLabeling
public import SourcePartitionSubsetGrouping

@[expose] public section

/-! Strict physical-size descent for the ACTUAL return-augmented block
recursion. Augmented vertex counts alone need not decrease at the first
step: the fresh return vertex replaces the old outside header. -/
namespace ReducibleFlow.Formal
universe u

structure MarkedReturnContext (state : MarkedStrongState.{u}) where
  fresh : state.carrier
  different : fresh ≠ state.header
  unmarked : ¬ state.marks fresh
  deletedSink : ∀ q, ¬ deleteVertex state.relation state.header fresh q

def markedPeelReturnContext (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    MarkedReturnContext (block.returnState state) where
  fresh := none
  different := by intro same; cases same
  unmarked := (marked_return_entry_and_fresh_unmarked state block).2
  deletedSink := marked_return_fresh_deleted_sink state block

theorem deleted_sink_reach_eq {V : Type u} {E : V → V → Prop} {h r q : V}
    (sink : ∀ q, ¬ deleteVertex E h r q)
    (path : Reach (deleteVertex E h) r q) : q = r := by
  induction path with
  | refl => rfl
  | @tail p q _ edge ih => exact False.elim (sink q (ih ▸ edge))

theorem marked_return_fat_top_block_excludes_fresh (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (t : state.carrier)
    (fat : ∃ a b, DeletedSCC state.relation state.header t a ∧
      DeletedSCC state.relation state.header t b ∧ a ≠ b) :
    ¬ DeletedSCC state.relation state.header t context.fresh := by
  intro member
  have same := deleted_sink_reach_eq context.deletedSink member.2.2
  obtain ⟨a, b, first, second, different⟩ := fat
  have aEq := deleted_sink_reach_eq context.deletedSink (same ▸ first.2.1)
  have bEq := deleted_sink_reach_eq context.deletedSink (same ▸ second.2.1)
  exact different (aEq.trans bEq.symm)

theorem marked_peel_return_vertex_count (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) :
    (block.returnState state).vertices.elements.length =
      (subtypeListing state.vertices block.region).elements.length + 1 := by
  exact option_listing_size _

theorem marked_peel_physical_child_size_lt (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) :
    (subtypeListing state.vertices block.region).elements.length < state.vertices.elements.length := by
  have split := subset_and_complement_size state.vertices block.region
  have positive := finite_listing_positive
    (subtypeListing state.vertices (fun v => ¬ block.region v))
    ⟨state.header, block.outsideHeader⟩
  omega

theorem marked_return_fat_top_physical_size_lt (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (t : state.carrier)
    (fat : ∃ a b, DeletedSCC state.relation state.header t a ∧
      DeletedSCC state.relation state.header t b ∧ a ≠ b) :
    (subtypeListing state.vertices (DeletedSCC state.relation state.header t)).elements.length <
      state.vertices.elements.length - 1 := by
  classical
  let S := DeletedSCC state.relation state.header t
  have outsideFresh := marked_return_fat_top_block_excludes_fresh state context t fat
  let complement := subtypeListing state.vertices (fun v => ¬ S v)
  let encode : Bool → {v // ¬ S v} := fun bit =>
    if bit then ⟨state.header, fun member => member.1 rfl⟩ else ⟨context.fresh, outsideFresh⟩
  have injective : ∀ a b, encode a = encode b → a = b := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact False.elim (context.different (congrArg Subtype.val eq))
    · exact False.elim (context.different (congrArg Subtype.val eq).symm)
    · rfl
  have two := cardinality_injection ⟨boolListing⟩ ⟨complement⟩ encode injective
  rw [cardinality_from_listing _ boolListing, cardinality_from_listing _ complement] at two
  have split := subset_and_complement_size state.vertices S
  change 2 ≤ (subtypeListing state.vertices (fun v => ¬ S v)).elements.length at two
  change (subtypeListing state.vertices S).elements.length < state.vertices.elements.length - 1
  omega

/-- Every genuine fat child of an augmented level has a smaller physical
rank. No callback, assumed termination or bounded prefix is used. -/
theorem marked_return_fat_child_rank_lt (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (t : state.carrier) (different : t ≠ state.header)
    (fat : ∃ a b, DeletedSCC state.relation state.header t a ∧
      DeletedSCC state.relation state.header t b ∧ a ≠ b) :
    ((markedTopPeelBlock state t different).returnState state).vertices.elements.length - 1 <
      state.vertices.elements.length - 1 := by
  rw [marked_peel_return_vertex_count]
  have bound := marked_return_fat_top_physical_size_lt state context t fat
  change (subtypeListing state.vertices (DeletedSCC state.relation state.header t)).elements.length + 1 - 1 < _
  omega

end ReducibleFlow.Formal

