module
public import FlatMarkedReturnCoreRefinedCount
public import SelectedEventAvoidance

@[expose] public section

/-! Canonical restoration of the only-R shoot-to-entry bits omitted by
FSP1core. Every sink-cover is recovered, with no validity assumption or
whole Is/M closure hidden in this interface. -/
namespace ReducibleFlow.Formal
universe u
open Classical

abbrev FlatMarkedOnlyRBits {V : Type u} (E : V → V → Prop) (r : V) :=
  {a : V // OnlyOutputNeighbor E r a} → Prop

def flatMarkedSplitReturnCover {V : Type u} (E : V → V → Prop) (r : V)
    (returns : CoverPredicate (Sink E)) : FlatMarkedDeferredReturnPredicate E r × FlatMarkedOnlyRBits E r := by
  refine ⟨⟨⟨fun a => returns.val a ∧ ¬ OnlyOutputNeighbor E r a, ?_⟩, ?_⟩, fun a => returns.val a.val⟩
  · intro a sink
    exact ⟨returns.property a sink, fun only => sink r only.1⟩
  · intro a only picked
    exact picked.2 only

def flatMarkedJoinReturnCover {V : Type u} (E : V → V → Prop) (r : V)
    (data : FlatMarkedDeferredReturnPredicate E r × FlatMarkedOnlyRBits E r) : CoverPredicate (Sink E) :=
  ⟨fun a => data.1.val.val a ∨ ∃ b : {a // OnlyOutputNeighbor E r a}, b.val = a ∧ data.2 b,
    fun a sink => Or.inl (data.1.val.property a sink)⟩

theorem flat_marked_join_split_return_cover {V : Type u} (E : V → V → Prop) (r : V)
    (returns : CoverPredicate (Sink E)) : flatMarkedJoinReturnCover E r (flatMarkedSplitReturnCover E r returns) = returns := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro (⟨picked, _⟩ | ⟨b, same, picked⟩)
    · exact picked
    · exact same ▸ picked
  · intro picked
    by_cases only : OnlyOutputNeighbor E r a
    · exact Or.inr ⟨⟨a, only⟩, rfl, picked⟩
    · exact Or.inl ⟨picked, only⟩

theorem flat_marked_split_join_return_cover {V : Type u} (E : V → V → Prop) (r : V)
    (data : FlatMarkedDeferredReturnPredicate E r × FlatMarkedOnlyRBits E r) :
    flatMarkedSplitReturnCover E r (flatMarkedJoinReturnCover E r data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext a
    apply propext
    constructor
    · rintro ⟨picked, notOnly⟩
      rcases picked with previous | ⟨b, same, _⟩
      · exact previous
      · exact False.elim (notOnly (same ▸ b.property))
    · intro previous
      exact ⟨Or.inl previous, fun only => data.1.property a only previous⟩
  · funext a
    apply propext
    constructor
    · rintro (previous | ⟨b, same, picked⟩)
      · exact False.elim (data.1.property a.val a.property previous)
      · exact (Subtype.ext same : b = a) ▸ picked
    · intro picked
      exact Or.inr ⟨a, rfl, picked⟩

noncomputable def flatMarkedOnlyRBitsListing {V : Type u} (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    FiniteListing (FlatMarkedOnlyRBits E r) :=
  let only := subtypeListing vertices (OnlyOutputNeighbor E r)
  predicateListing only.elements only.complete

theorem flat_marked_onlyR_bits_count {V : Type u} (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    finiteCardinality ⟨flatMarkedOnlyRBitsListing vertices E r⟩ = 2 ^ graphMonopolyCount vertices E r := by
  unfold flatMarkedOnlyRBitsListing
  rw [cardinality_predicates, selection_size_listing]
  rfl

theorem flat_marked_return_completion_WHOLE_count {V : Type u} (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    finiteCardinality ⟨coverPredicateListing vertices (Sink E)⟩ =
      finiteCardinality ⟨flatMarkedDeferredReturnListing vertices E r⟩ * 2 ^ graphMonopolyCount vertices E r := by
  have complete := cardinality_bijection ⟨coverPredicateListing vertices (Sink E)⟩
    ⟨productListing (flatMarkedDeferredReturnListing vertices E r) (flatMarkedOnlyRBitsListing vertices E r)⟩
    (flatMarkedSplitReturnCover E r) (flatMarkedJoinReturnCover E r)
    (flat_marked_join_split_return_cover E r) (flat_marked_split_join_return_cover E r)
  rw [complete, cardinality_product ⟨flatMarkedDeferredReturnListing vertices E r⟩
    ⟨flatMarkedOnlyRBitsListing vertices E r⟩, flat_marked_onlyR_bits_count vertices E r]

noncomputable def flatMarkedCompletedReturnCoreGraph {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    FlatStrongGraph (Option V) none :=
  flatStrongDataToGraph vertices ⟨code.1.val, code.2.1, flatMarkedJoinReturnCover code.1.val.val r (code.2.2, bits)⟩

theorem flat_marked_completed_return_core_old_relation {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    graphOldRelation (flatMarkedCompletedReturnCoreGraph vertices r code bits) = code.1.val.val := rfl

theorem flat_marked_completed_return_core_FULL_q {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    graphInDegree (optionListing vertices) (flatMarkedCompletedReturnCoreGraph vertices r code bits).val (some r) =
      (flatMarkedReturnCoreCodeKey vertices r code).1 := by
  unfold graphInDegree
  rw [selection_size_option_split]
  change (if code.2.1.val r then 1 else 0) + graphInDegree vertices code.1.val.val r =
    graphInDegree vertices code.1.val.val r + (if code.2.1.val r then 1 else 0)
  exact Nat.add_comm _ _

theorem flat_marked_completed_return_core_only_entry {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) (b : Option V) :
    (flatMarkedCompletedReturnCoreGraph vertices r code bits).val (some r) b ↔ b = none := by
  cases b with
  | none =>
    constructor
    · intro _; rfl
    · intro _
      exact (flatMarkedJoinReturnCover code.1.val.val r (code.2.2, bits)).property r code.1.property
  | some b =>
    constructor
    · intro edge; exact False.elim (code.1.property b edge)
    · intro equal; cases equal

theorem flat_marked_completed_onlyR_return_iff {V : Type u} (vertices : FiniteListing V) (r : V)
    (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r)
    (a : {a // OnlyOutputNeighbor code.1.val.val r a}) :
    (flatMarkedCompletedReturnCoreGraph vertices r code bits).val (some a.val) none ↔ bits a := by
  change (code.2.2.val.val a.val ∨ ∃ b : {a // OnlyOutputNeighbor code.1.val.val r a}, b.val = a.val ∧ bits b) ↔ bits a
  constructor
  · rintro (old | ⟨b, same, picked⟩)
    · exact False.elim (code.2.2.property a.val a.property old)
    · exact (Subtype.ext same : b = a) ▸ picked
  · intro picked
    exact Or.inr ⟨a, rfl, picked⟩

theorem flat_marked_onlyR_selected_bits_off_count {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (r : V) (selected : {a // OnlyOutputNeighbor E r a} → Prop) :
    finiteCardinality ⟨avoidingPredicateListing (subtypeListing vertices (OnlyOutputNeighbor E r)) selected⟩ =
      2 ^ (graphMonopolyCount vertices E r -
        selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected) := by
  rw [avoiding_predicate_count, selection_size_listing]
  rfl

theorem flat_marked_completed_onlyR_shell_deleted_sink {V C L : Type u} (vertices : FiniteListing V)
    (r : V) (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r)
    (a : {a // OnlyOutputNeighbor code.1.val.val r a}) {portal : C} {focus : Option V}
    (shell : FlatMarkedShellData C L (Option V) portal none focus)
    (core : shell.core = flatMarkedCompletedReturnCoreGraph vertices r code bits) :
    Sink (deleteVertex (flatMarkedShellRelation shell) (.inr (.inr (some r)))) (.inr (.inr (some a.val))) ↔
      ¬ bits a ∧ ¬ shell.portalHits (some a.val) ∧ ∀ l, ¬ shell.limbo.snd.snd.val (some a.val) l := by
  have distinct : a.val ≠ r := by
    intro same
    have edge := a.property.1
    rw [same] at edge
    exact code.1.property r edge
  have sourceDifferent : (Sum.inr (Sum.inr (some a.val)) : Sum C (Sum L (Option V))) ≠ .inr (.inr (some r)) := by
    intro same
    exact distinct (Option.some.inj (Sum.inr.inj (Sum.inr.inj same)))
  constructor
  · intro sink
    refine ⟨?_, ?_, ?_⟩
    · intro picked
      apply sink (.inr (.inr none))
      refine ⟨sourceDifferent, by simp, ?_⟩
      change shell.core.val (some a.val) none
      rw [core]
      exact (flat_marked_completed_onlyR_return_iff vertices r code bits a).mpr picked
    · intro picked
      exact sink (.inl portal) ⟨sourceDifferent, by simp, rfl, picked⟩
    · intro l edge
      exact sink (.inr (.inl l)) ⟨sourceDifferent, by simp, edge⟩
  · rintro ⟨notReturned, noPortal, noLimbo⟩ b edge
    rcases edge with ⟨_, targetDifferent, actual⟩
    cases b with
    | inl c => exact noPortal actual.2
    | inr b =>
      cases b with
      | inl l => exact noLimbo l actual
      | inr b =>
        cases b with
        | none =>
          change shell.core.val (some a.val) none at actual
          rw [core] at actual
          exact notReturned ((flat_marked_completed_onlyR_return_iff vertices r code bits a).mp actual)
        | some b =>
          change shell.core.val (some a.val) (some b) at actual
          rw [core] at actual
          have only : b = r := a.property.2 b actual
          exact targetDifferent (congrArg (fun v => Sum.inr (Sum.inr (some v))) only)

end ReducibleFlow.Formal

