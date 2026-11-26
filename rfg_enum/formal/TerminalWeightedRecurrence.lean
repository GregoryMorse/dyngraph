module
public import TerminalPredecessorMass
public import TerminalBlockPartition
public import ProtectedOuterSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem terminal_graph_weight_flat_nonflat (vertices : FiniteListing V) (a b : V)
    (weight : (V → V → Prop) → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph => weight graph.val)).sum =
      ((flatTerminalGraphListing vertices a b).elements.map (fun graph => weight graph.val)).sum +
        ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph => weight graph.val)).sum := by
  let labels : LabelIso (TwoRootTerminalGraph V a b)
      (Sum (FlatTerminalGraph V a b) (NonflatTerminalGraph V a b)) :=
    ⟨terminalFlatSplit, terminalFlatMerge, terminal_flat_merge_split, terminal_flat_split_merge⟩
  have transported := weighted_sum_relabel (twoRootTerminalGraphListing vertices a b)
    (sumListing (flatTerminalGraphListing vertices a b) (nonflatTerminalGraphListing vertices a b))
    labels (fun graph => weight graph.val) (fun data => weight (terminalFlatMerge data).val) (by
      intro graph
      exact congrArg (fun graph : TwoRootTerminalGraph V a b => weight graph.val)
        (terminal_flat_merge_split graph).symm)
  exact transported.trans (by simp only [sumListing, List.map_append, List.map_map,
    List.sum_append, Function.comp_def, terminalFlatMerge])

theorem terminal_nonflat_block_weight_sum (vertices : FiniteListing V) (a b : V)
    (weight : (V → V → Prop) → Nat) :
    ((nonflatTerminalGraphListing vertices a b).elements.map (fun graph => weight graph.val)).sum =
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        ((selectedBlockTerminalGraphListing vertices a b block.val).elements.map
          (fun graph => weight graph.val)).sum)).sum := by
  let labels : LabelIso (NonflatTerminalGraph V a b) (BlockedTerminalGraph V a b) :=
    ⟨terminalBlockEncode, terminalBlockDecode, terminal_block_graph_roundtrip, terminal_block_data_roundtrip⟩
  have transported := weighted_sum_relabel (nonflatTerminalGraphListing vertices a b)
    (blockedTerminalGraphListing vertices a b) labels (fun graph => weight graph.val)
    (fun data => weight data.snd.val) (fun _ => rfl)
  exact transported.trans (weighted_sigma_sum _ _ _)

noncomputable def selectedTerminalBlockLabels {a b : V} {c d : W} {S : V → Prop} {T : W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (blocks : ∀ v, T (labels.forward v) ↔ S v) :
    LabelIso (SelectedBlockTerminalGraph V a b S) (SelectedBlockTerminalGraph W c d T) where
  forward := transportSelectedBlockTerminalGraph labels target first second blocks
  backward := transportSelectedBlockTerminalGraph labels.symm source (label_iso_backward_root labels first)
    (label_iso_backward_root labels second) (fun v => by
      simpa only [LabelIso.symm, labels.right_inverse] using (blocks (labels.backward v)).symm)
  left_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val)
  right_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem selected_terminal_block_mass_relabel {a b : V} {c d : W} {S : V → Prop} {T : W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (blocks : ∀ v, T (labels.forward v) ↔ S v) (leftWeight : V → Nat) (rightWeight : W → Nat)
    (weights : ∀ v, leftWeight v = rightWeight (labels.forward v)) :
    ((selectedBlockTerminalGraphListing source a b S).elements.map
      (fun graph => graphMassWeight source leftWeight graph.val)).sum =
      ((selectedBlockTerminalGraphListing target c d T).elements.map
        (fun graph => graphMassWeight target rightWeight graph.val)).sum := by
  apply weighted_sum_relabel _ _ (selectedTerminalBlockLabels source target labels first second blocks)
  intro graph
  exact graph_mass_relabel source target (transportedRelationIso labels graph.val) leftWeight rightWeight weights

theorem selected_terminal_block_mass_split (vertices : FiniteListing V) (weight : V → Nat) {a b : V}
    (S : V → Prop) (outside : ¬ S a) (inside : S b) :
    ((selectedBlockTerminalGraphListing vertices a b S).elements.map
      (fun graph => graphMassWeight vertices weight graph.val)).sum =
      ((fixedBlockTerminalGraphListing (subtypeListing vertices S)
        (subtypeListing vertices (fun v => ¬ S v)) ⟨a, outside⟩ ⟨b, inside⟩).elements.map
        (fun graph => graphMassWeight
          (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v)))
          (Sum.elim (fun v => weight v.val) (fun v => weight v.val)) graph.val)).sum := by
  classical
  let labels := predicateLabelIso S
  have first : labels.forward a = Sum.inr ⟨a, outside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, outside]
  have second : labels.forward b = Sum.inl ⟨b, inside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, inside]
  apply selected_terminal_block_mass_relabel vertices
    (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v))) labels
    first second (predicate_split_terminal_block S)
  intro v
  by_cases member : S v <;> simp [labels, predicateLabelIso, predicateSplit, member]

/-- The weighted terminal recurrence is over canonical labeled blocks.
Its inner terms are evaluated smaller terminal families, not arbitrary
digraph searches or a recurrence supplied as a premise. -/
theorem two_root_terminal_mass_block_recurrence (vertices : FiniteListing V) (weight : V → Nat)
    {a b : V} (away : b ≠ a) :
    twoRootTerminalMass vertices weight a b =
      Factorial (vertices.elements.length - 2) *
        (weight a ^ (vertices.elements.length - 1) *
          ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        Factorial ((complementListing vertices block).elements.length - 1) *
          terminalExteriorMass (complementListing vertices block) (fun v => weight v.val) ⟨a, block.property.1⟩ *
          ((blockListing vertices block).elements.map (fun entry =>
            ((twoRootTerminalGraphListing (blockListing vertices block) entry ⟨b, block.property.2⟩).elements.map
              (fun inner => graphMassWeight (blockListing vertices block) (fun v => weight v.val) inner.val *
                (weight entry.val + weight (terminalPredecessor (blockListing vertices block) inner).val))).sum)).sum)).sum := by
  unfold twoRootTerminalMass
  rw [terminal_graph_weight_flat_nonflat vertices a b,
    flat_terminal_graph_mass_sum vertices weight away, terminal_nonflat_block_weight_sum vertices a b]
  apply congrArg (fun value => Factorial (vertices.elements.length - 2) *
    (weight a ^ (vertices.elements.length - 1) *
      ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  rw [selected_terminal_block_mass_split vertices weight block.val block.property.1 block.property.2]
  exact terminal_fixed_block_mass_evaluated _ _ _ _ _ _

end ReducibleFlow.Formal

