module
public import MarkedTowerPlacementCoreShape
public import CoverageLift
public import SumCounting

@[expose] public section

/-! The entire transposed physical exit-placement family has the scalar
coverage count: rows are parent target slots, free/mandatory columns are
actual child vertices. Both split incidence maps preserve every arc. -/
namespace ReducibleFlow.Formal
universe u v
variable {R : Type u} {T : Type v}

noncomputable def towerExitSplitLabels (rows : FiniteListing R) (above : T → Prop) :
    LabelIso (ExitLiftEdges R T (fun t => ¬ above t))
      {graph : RequiredColumns R (Sum {t // above t} {t // ¬ above t}) MandatoryTarget //
        AllHit rows.elements (RowHit graph)} where
  forward := fun edges => ⟨⟨fun r column => edges.val (predicateMerge column) r, by
    intro column mandatory
    cases column with
    | inl free => exact False.elim mandatory
    | inr settled => exact edges.property.2 settled.val settled.property⟩, by
    intro r _
    obtain ⟨t, hit⟩ := edges.property.1 r
    exact ⟨predicateSplit above t, by simpa only [predicate_merge_split] using hit⟩⟩
  backward := fun graph => ⟨fun t r => graph.val.val r (predicateSplit above t), (by
    intro r
    obtain ⟨column, hit⟩ := graph.property r (rows.complete r)
    exact ⟨predicateMerge column, by simpa only [predicate_split_merge] using hit⟩), (by
    classical
    intro t settled
    obtain ⟨r, hit⟩ := graph.val.property (.inr ⟨t, settled⟩) trivial
    refine ⟨r, ?_⟩
    simpa only [predicateSplit, dite_eq_right settled] using hit)⟩
  left_inverse := by
    intro edges
    apply Subtype.ext
    funext t r
    exact congrArg (fun t => edges.val t r) (predicate_merge_split above t)
  right_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    funext r column
    exact congrArg (graph.val.val r) (predicate_split_merge above column)

theorem tower_exit_placement_scalar_formula (rows : FiniteListing R) (vertices : FiniteListing T) (above : T → Prop) :
    (finiteCardinality ⟨exitLiftEdgesListing rows vertices (fun t => ¬ above t)⟩ : Int) =
      IntPrefixSum (rows.elements.length + 1) (fun z =>
        AlternatingSign (rows.elements.length - z) * (Binomial rows.elements.length z : Int) *
          ((2 ^ (z * (subtypeListing vertices above).elements.length) : Nat) : Int) *
          (((2 ^ z - 1) ^ (subtypeListing vertices (fun t => ¬ above t)).elements.length : Nat) : Int)) := by
  let free := subtypeListing vertices above
  let settled := subtypeListing vertices (fun t => ¬ above t)
  let labels := towerExitSplitLabels rows above
  have count := cardinality_bijection ⟨exitLiftEdgesListing rows vertices (fun t => ¬ above t)⟩
    ⟨fullHitListing (requiredColumnsListing rows (sumListing free settled) MandatoryTarget) rows RowHit⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have actual : finiteCardinality ⟨exitLiftEdgesListing rows vertices (fun t => ¬ above t)⟩ =
      BipartiteCoverageNumber rows free settled := count
  rw [actual]
  exact bipartite_coverage_source_sieve rows free settled

/-- Full independent original placement/data fiber, with actual t/a/b
coordinates. In particular the t coordinate is the outgoing TARGET count. -/
theorem marked_tower_whole_fiber_scalar_lift (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerPlacementDataListing state loopless q ret⟩ : Int) =
      IntPrefixSum ((markedTowerTargetSlots state q ret).elements.length + 1) (fun z =>
        AlternatingSign ((markedTowerTargetSlots state q ret).elements.length - z) *
          (Binomial (markedTowerTargetSlots state q ret).elements.length z : Int) *
          ((2 ^ (z * (subtypeListing (markedTowerExitSources state loopless q)
            (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length) : Nat) : Int) *
          (((2 ^ z - 1) ^ (subtypeListing (markedTowerExitSources state loopless q)
            (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length : Nat) : Int)) := by
  rw [marked_tower_whole_placement_fiber_count]
  exact tower_exit_placement_scalar_formula (markedTowerTargetSlots state q ret)
    (markedTowerExitSources state loopless q) (fun a => MarkedTowerAboveExit state loopless ret a.val)

end ReducibleFlow.Formal

