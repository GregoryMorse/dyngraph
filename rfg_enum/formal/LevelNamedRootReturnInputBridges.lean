module
public import LevelNamedInputSelectedFamilies

@[expose] public section

/-! ORIGINAL R and M input registrations on EVERY proper finite labeled
frame and supplied child indexing, preserving direct named getters. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelRootNamedChildInputSelection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1))
    {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds none) : Prop :=
  ∀ child, bipartiteOutDegree listing graph.val (indexing.forward child).val = (degrees child).val

theorem level_root_named_child_input_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1))
    {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds none) :
    LevelRootNamedChildInputSelection listing indexing degrees graph ↔
      LevelNamedChildInputSelection listing indexing none (fun child => (degrees child, false)) 0 graph := by
  constructor
  · intro selected
    refine ⟨?_, rfl⟩
    intro child
    apply Prod.ext
    · exact selected child
    · simp [levelActualReturnShot]
  · rintro ⟨keys, _⟩
    intro child
    exact congrArg (fun key : Nat × Bool => key.1) (keys child)

def levelRootNamedChildInputGetterLabels (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1))
    (h : V) (seeds : V → Prop) :
    LabelIso {graph : LevelMarkedFlatGraph V h seeds none // LevelRootNamedChildInputSelection listing indexing degrees graph}
      {graph : LevelMarkedFlatGraph V h seeds none //
        LevelNamedChildInputSelection listing indexing none (fun child => (degrees child, false)) 0 graph} where
  forward := fun graph => ⟨graph.val, (level_root_named_child_input_selection listing indexing degrees graph.val).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_root_named_child_input_selection listing indexing degrees graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_root_named_input_native_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
      (LevelRootNamedChildInputSelection listing indexing degrees)⟩ =
        levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
          (selectionSize listing.elements marks) degrees := by
  let labels := levelRootNamedChildInputGetterLabels listing indexing degrees h (fun vertex => marks vertex ∨ children vertex)
  have counted := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
      (LevelRootNamedChildInputSelection listing indexing degrees)⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
      (LevelNamedChildInputSelection listing indexing none (fun child => (degrees child, false)) 0)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [levelRootNativeTableCoefficient, ite_eq_right (by have positive := finite_listing_positive listing h; omega)]
  exact counted.trans (level_named_input_native_coefficient_count listing colors indexing (fun child => (degrees child, false)) 0)

theorem level_return_named_input_native_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNamedChildInputSelection listing indexing (some r) word returnIn)⟩ =
        levelReturnNativeTableCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word returnIn :=
  level_named_input_native_coefficient_count listing colors indexing word returnIn

theorem level_root_native_sparse_labeled_entry (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) (value : Nat) :
    (degrees, value) ∈ levelRootNativeSparseTable listing.elements.length (selectionSize listing.elements children)
      (selectionSize listing.elements marks) ↔
        value = finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
          (LevelRootNamedChildInputSelection listing indexing degrees)⟩ ∧ value ≠ 0 := by
  rw [level_root_native_sparse_entry, ← level_root_named_input_native_count listing colors indexing degrees]

theorem level_return_native_sparse_labeled_entry (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1))
    (value : Nat) :
    (key, value) ∈ levelReturnNativeSparseTable (listing.elements.length - 1) (selectionSize listing.elements children)
      (selectionSize listing.elements marks) ↔
        value = finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
          (LevelNamedChildInputSelection listing indexing (some r) key.1 key.2.val)⟩ ∧ value ≠ 0 := by
  rw [level_return_native_sparse_entry, ← level_return_named_input_native_count listing colors indexing key.1 key.2.val]

end ReducibleFlow.Formal

