module
public import SelfcoreWholeChainMatrixCellRecovery

@[expose] public section

/-! Once the first native choice is fixed, the remaining physical graph is
recovered losslessly by a choice-independent suffix carrier relabeling. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreFixedPhysicalSuffixOuterLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (size : Nat) :
  LabelIso (SelfcoreFixedPhysicalOuterCarrier remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier size)
    (SelfcoreFixedPhysicalOuterCarrier (level::remaining) state.carrier size) := by
  let labels := selfcoreFixedPhysicalChainSeedRelabel remaining
    (selfcoreActualMFixedPhysicalLabels level remaining state choice)
  exact {
    forward := fun v => match v with | .inl q => .inl q | .inr a => .inr (labels.forward a)
    backward := fun v => match v with | .inl q => .inl q | .inr a => .inr (labels.backward a)
    left_inverse := by
      intro v
      cases v with
      | inl q => rfl
      | inr a => exact congrArg Sum.inr (labels.left_inverse a)
    right_inverse := by
      intro v
      cases v with
      | inl q => rfl
      | inr a => exact congrArg Sum.inr (labels.right_inverse a) }

theorem selfcore_WHOLE_fixed_suffix_ALL_outer_physical_decodes_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (size : Nat) (degree : Nat)
    (tail : SelfcoreLiteralNativeWholeMatrixCode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) degree)
    (v : SelfcoreFixedPhysicalOuterCarrier remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier size) :
  (selfcoreWHOLEChainFixedOuterPhysicalLabels (level::remaining) state ⟨choice,tail.fst⟩ size).backward
      ((selfcoreFixedPhysicalSuffixOuterLabels level remaining state choice size).forward v)=
    (selfcoreWHOLEChainFixedOuterPhysicalLabels remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail.fst size).backward v := by
  cases v with
  | inl q => rfl
  | inr a =>
    exact congrArg (fun body => Sum.inr
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail.fst).backward body))
      ((selfcoreFixedPhysicalChainSeedRelabel remaining
        (selfcoreActualMFixedPhysicalLabels level remaining state choice)).left_inverse a)

theorem selfcore_WHOLE_fixed_suffix_ALL_graph_cells_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (tail : SelfcoreLiteralNativeWholeMatrixCode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice)
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (a b : SelfcoreFixedPhysicalOuterCarrier remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier size) :
  (selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state ⟨choice,tail.fst⟩ size primitive tail.snd).val
      ((selfcoreFixedPhysicalSuffixOuterLabels level remaining state choice size).forward a)
      ((selfcoreFixedPhysicalSuffixOuterLabels level remaining state choice size).forward b)=
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail.fst size primitive tail.snd).val a b := by
  let whole := selfcoreWHOLEChainFixedOuterPhysicalLabels (level::remaining) state ⟨choice,tail.fst⟩ size
  let suffix := selfcoreWHOLEChainFixedOuterPhysicalLabels remaining
    (selfcoreLiteralNativeChainAdvance level remaining state choice) tail.fst size
  let labels := selfcoreFixedPhysicalSuffixOuterLabels level remaining state choice size
  let E := (selfcoreLiteralNativeChainOuterGraph remaining
    (selfcoreLiteralNativeChainAdvance level remaining state choice) tail.fst size primitive tail.snd).val
  have first := selfcore_WHOLE_fixed_suffix_ALL_outer_physical_decodes_exact level remaining state choice size _ tail a
  have second := selfcore_WHOLE_fixed_suffix_ALL_outer_physical_decodes_exact level remaining state choice size _ tail b
  exact (congrArg (fun v => E v (whole.backward (labels.forward b))) first).trans
    (congrArg (E (suffix.backward a)) second)

theorem selfcore_WHOLE_fixed_graph_equality_forces_suffix_graph_equality
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeWholeMatrixCode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice)
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state ⟨choice,first.fst⟩ size primitive first.snd=
      selfcoreLiteralWHOLEFixedPhysicalOuterGraph (level::remaining) state ⟨choice,second.fst⟩ size primitive second.snd) :
  selfcoreLiteralWHOLEFixedPhysicalOuterGraph remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) first.fst size primitive first.snd=
    selfcoreLiteralWHOLEFixedPhysicalOuterGraph remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) second.fst size primitive second.snd := by
  apply Subtype.ext
  funext a b
  let labels := selfcoreFixedPhysicalSuffixOuterLabels level remaining state choice size
  have left := selfcore_WHOLE_fixed_suffix_ALL_graph_cells_exact level remaining state choice size primitive first a b
  have right := selfcore_WHOLE_fixed_suffix_ALL_graph_cells_exact level remaining state choice size primitive second a b
  have moved := congrArg (fun graph => graph.val (labels.forward a) (labels.forward b)) same
  exact left.symm.trans (moved.trans right)

end ReducibleFlow.Formal

