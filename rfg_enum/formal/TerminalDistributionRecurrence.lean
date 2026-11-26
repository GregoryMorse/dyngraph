module
public import TerminalWeightedObserver

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem terminal_graph_observed_flat_nonflat (vertices : FiniteListing V) (weight : V → Nat)
    (a b : V) (observe : V → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph))).sum =
      ((flatTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices weight graph.val *
          observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum +
      ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices weight graph.val *
          observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum := by
  let labels : LabelIso (TwoRootTerminalGraph V a b)
      (Sum (FlatTerminalGraph V a b) (NonflatTerminalGraph V a b)) :=
    ⟨terminalFlatSplit, terminalFlatMerge, terminal_flat_merge_split, terminal_flat_split_merge⟩
  let graphWeight : TwoRootTerminalGraph V a b → Nat := fun graph =>
    graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph)
  have transported := weighted_sum_relabel (twoRootTerminalGraphListing vertices a b)
    (sumListing (flatTerminalGraphListing vertices a b) (nonflatTerminalGraphListing vertices a b))
    labels graphWeight (fun data => graphWeight (terminalFlatMerge data))
    (fun graph => congrArg graphWeight (terminal_flat_merge_split graph).symm)
  exact transported.trans (by simp only [sumListing, List.map_append, List.map_map,
    List.sum_append, Function.comp_def, terminalFlatMerge, graphWeight])

theorem terminal_nonflat_block_observed_sum (vertices : FiniteListing V) (weight : V → Nat)
    (a b : V) (observe : V → Nat) :
    ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val *
        observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum =
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        ((selectedBlockTerminalGraphListing vertices a b block.val).elements.map (fun graph =>
          graphMassWeight vertices weight graph.val *
            observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum)).sum := by
  let labels : LabelIso (NonflatTerminalGraph V a b) (BlockedTerminalGraph V a b) :=
    ⟨terminalBlockEncode, terminalBlockDecode, terminal_block_graph_roundtrip, terminal_block_data_roundtrip⟩
  have transported := weighted_sum_relabel (nonflatTerminalGraphListing vertices a b)
    (blockedTerminalGraphListing vertices a b) labels
    (fun graph => graphMassWeight vertices weight graph.val *
      observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))
    (fun data => graphMassWeight vertices weight data.snd.val *
      observe (terminalPredecessor vertices ⟨data.snd.val, data.snd.property.1⟩)) (fun _ => rfl)
  exact transported.trans (weighted_sigma_sum _ _ _)

theorem selected_terminal_block_observed_relabel {a b : V} {c d : W} {S : V → Prop} {T : W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (blocks : ∀ v, T (labels.forward v) ↔ S v) (leftWeight : V → Nat) (rightWeight : W → Nat)
    (weights : ∀ v, leftWeight v = rightWeight (labels.forward v))
    (leftObserve : V → Nat) (rightObserve : W → Nat)
    (observations : ∀ v, leftObserve v = rightObserve (labels.forward v)) :
    ((selectedBlockTerminalGraphListing source a b S).elements.map (fun graph =>
      graphMassWeight source leftWeight graph.val *
        leftObserve (terminalPredecessor source ⟨graph.val, graph.property.1⟩))).sum =
      ((selectedBlockTerminalGraphListing target c d T).elements.map (fun graph =>
        graphMassWeight target rightWeight graph.val *
          rightObserve (terminalPredecessor target ⟨graph.val, graph.property.1⟩))).sum := by
  apply weighted_sum_relabel _ _ (selectedTerminalBlockLabels source target labels first second blocks)
  intro graph
  have mass := graph_mass_relabel source target (transportedRelationIso labels graph.val) leftWeight rightWeight weights
  have predecessor := terminal_predecessor_graph_iso source target ⟨graph.val, graph.property.1⟩
    ⟨(transportSelectedBlockTerminalGraph labels target first second blocks graph).val,
      (transportSelectedBlockTerminalGraph labels target first second blocks graph).property.1⟩
    (transportedRelationIso labels graph.val) first
  change labels.forward (terminalPredecessor source ⟨graph.val, graph.property.1⟩) = _ at predecessor
  rw [mass, observations, predecessor]
  rfl

theorem selected_terminal_block_observed_split (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (S : V → Prop) (outside : ¬ S a) (inside : S b) (observe : V → Nat) :
    ((selectedBlockTerminalGraphListing vertices a b S).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val *
        observe (terminalPredecessor vertices ⟨graph.val, graph.property.1⟩))).sum =
      ((fixedBlockTerminalGraphListing (subtypeListing vertices S)
        (subtypeListing vertices (fun v => ¬ S v)) ⟨a, outside⟩ ⟨b, inside⟩).elements.map (fun graph =>
        graphMassWeight (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v)))
          (Sum.elim (fun v => weight v.val) (fun v => weight v.val)) graph.val *
          observe (predicateMerge (terminalPredecessor
            (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v)))
              ⟨graph.val, graph.property.1⟩)))).sum := by
  classical
  let labels := predicateLabelIso S
  have first : labels.forward a = Sum.inr ⟨a, outside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, outside]
  have second : labels.forward b = Sum.inl ⟨b, inside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, inside]
  refine selected_terminal_block_observed_relabel vertices
    (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v))) labels
    first second (predicate_split_terminal_block S) weight
    (Sum.elim (fun v => weight v.val) (fun v => weight v.val)) ?_
    observe (fun v => observe (predicateMerge v)) ?_
  · intro v
    by_cases member : S v <;> simp [labels, predicateLabelIso, predicateSplit, member]
  · intro v
    exact congrArg observe (predicate_merge_split S v).symm

noncomputable def terminalBlockObservedTerm (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (block : TerminalBlock V a b) (observe : V → Nat) : Nat :=
  let inside := blockListing vertices block
  let outside := complementListing vertices block
  terminalExteriorMass outside (fun v => weight v.val) ⟨a, block.property.1⟩ *
    (inside.elements.map (fun entry => (inside.elements.map (fun p =>
      terminalPredecessorMass inside (fun v => weight v.val) entry ⟨b, block.property.2⟩ p *
        ((terminalOuterOrderListing outside ⟨a, block.property.1⟩).elements.map (fun order =>
          weight entry.val * observe (predicateMerge
            (terminalSourcePort entry (terminalOuterOrderEnd outside ⟨a, block.property.1⟩ order))) +
          weight p.val * observe (predicateMerge
            (terminalSourcePort p (terminalOuterOrderEnd outside ⟨a, block.property.1⟩ order))))).sum)).sum)).sum

/-- Full predecessor-sensitive recursion on original labels. Every
nested term calls only the smaller inner predecessor distribution;
the exterior is constructed from orders and the two allowed exits. -/
theorem two_root_terminal_observed_recurrence (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) (observe : V → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices weight graph.val * observe (terminalPredecessor vertices graph))).sum =
      (weight a ^ (vertices.elements.length - 1) *
        ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) *
        ((rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩).elements.map
          (fun order => observe (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val)).sum +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockObservedTerm vertices weight block observe)).sum := by
  rw [terminal_graph_observed_flat_nonflat, flat_terminal_observed_mass vertices weight away observe,
    terminal_nonflat_block_observed_sum]
  apply congrArg (fun value =>
    (weight a ^ (vertices.elements.length - 1) *
      ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) *
      ((rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩).elements.map
        (fun order => observe (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val)).sum + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  rw [selected_terminal_block_observed_split vertices weight block.val block.property.1 block.property.2]
  exact terminal_fixed_block_observed_recurrence _ _ _ _ _ _ (fun v => observe (predicateMerge v))

theorem terminal_predecessor_distribution_recurrence [DecidableEq V] (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) (p : V) :
    terminalPredecessorMass vertices weight a b p =
      (weight a ^ (vertices.elements.length - 1) *
        ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) *
        ((rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩).elements.map
          (fun order => if (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val = p
            then 1 else 0)).sum +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockObservedTerm vertices weight block (fun v => if v = p then 1 else 0))).sum := by
  classical
  have counted : terminalPredecessorMass vertices weight a b p =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices weight graph.val *
          (if terminalPredecessor vertices graph = p then 1 else 0))).sum := by
    unfold terminalPredecessorMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases same : terminalPredecessor vertices graph = p <;> simp [same]
  exact counted.trans (two_root_terminal_observed_recurrence vertices weight away (fun v => if v = p then 1 else 0))

theorem terminal_distribution_inner_smaller (vertices : FiniteListing V) {a b : V}
    (block : TerminalBlock V a b) :
    (blockListing vertices block).elements.length < vertices.elements.length := by
  have bound := anchored_block_size_bounded vertices block
  have positive := List.length_pos_of_mem (vertices.complete a)
  omega

end ReducibleFlow.Formal

