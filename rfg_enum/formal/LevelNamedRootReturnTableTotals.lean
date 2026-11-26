module
public import LevelRootNamedInputCompleteKeys

@[expose] public section

/-! ENTIRE ORIGINAL root/return families equal the genuine full AND sparse
table totals on arbitrary labeled inputs. Zero removal preserves every weight. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_root_named_input_key_native_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    finiteCardinality ⟨levelRootNamedInputKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children indexing degrees⟩ =
      levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks) degrees := by
  let labels := levelRootNamedInputKeyGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children indexing degrees
  have counted := cardinality_bijection
    ⟨levelRootNamedInputKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children indexing degrees⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
      (LevelRootNamedChildInputSelection listing indexing degrees)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_root_named_input_native_count listing colors indexing degrees)

theorem level_root_named_input_table_total_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none⟩ =
      ((levelRootNativeTable listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum := by
  have grouped := level_root_named_input_complete_key_sum listing h (fun vertex => marks vertex ∨ children vertex) children indexing
  rw [levelRootNativeTable, List.map_map]
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro degrees _
  exact level_root_named_input_key_native_count listing colors indexing degrees

theorem level_return_named_input_table_total_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r)⟩ =
      ((levelReturnNativeTable (listing.elements.length - 1) (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum :=
  level_named_input_native_total_count listing colors indexing

theorem level_named_table_zero_filter_weight_sum (rows : List (V × Nat)) :
    ((rows.filter (fun entry => decide (entry.2 ≠ 0))).map Prod.snd).sum = (rows.map Prod.snd).sum := by
  induction rows with
  | nil => rfl
  | cons entry rows ih =>
    simp only [decide_not] at ih
    by_cases zero : entry.2 = 0 <;> simp [zero, ih]

theorem level_root_native_sparse_weight_sum (vertices children marks : Nat) :
    ((levelRootNativeSparseTable vertices children marks).map Prod.snd).sum =
      ((levelRootNativeTable vertices children marks).map Prod.snd).sum :=
  level_named_table_zero_filter_weight_sum _

theorem level_return_native_sparse_weight_sum (vertices children marks : Nat) :
    ((levelReturnNativeSparseTable vertices children marks).map Prod.snd).sum =
      ((levelReturnNativeTable vertices children marks).map Prod.snd).sum :=
  level_named_table_zero_filter_weight_sum _

theorem level_root_named_input_sparse_total_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none⟩ =
      ((levelRootNativeSparseTable listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum :=
  (level_root_named_input_table_total_count listing colors indexing).trans (level_root_native_sparse_weight_sum _ _ _).symm

theorem level_return_named_input_sparse_total_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r)⟩ =
      ((levelReturnNativeSparseTable (listing.elements.length - 1) (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum :=
  (level_return_named_input_table_total_count listing colors indexing).trans (level_return_native_sparse_weight_sum _ _ _).symm

end ReducibleFlow.Formal

