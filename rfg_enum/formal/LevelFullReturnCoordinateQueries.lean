module
public import LevelReducedReturnNativeTables

@[expose] public section

/-! The paper G query retains FULL root degree, FULL child-degree
histogram and FULL Q together. It executes the complete native key sum. -/
namespace ReducibleFlow.Formal

def levelFiniteFullReturnCoordinateKey {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelFiniteRefinedKey parentSize chi :=
  (key.1, (fun tag => ⟨levelFiniteFullChildHistogram key tag, by
    unfold levelFiniteFullChildHistogram
    split
    · exact (key.2.1 _).isLt
    · exact Nat.zero_lt_succ chi⟩), key.2.2)

def levelNativeFullReturnCoordinateKeyCheck (parentSize chi : Nat) (target key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  decide (key.1 = target.1) && levelNativeFullChildReturnCheck parentSize chi (fun tag => (target.2.1 tag).val) target.2.2.val key

theorem level_native_full_return_coordinate_key_check (parentSize chi : Nat) (target key : LevelFiniteRefinedKey parentSize chi) :
    levelNativeFullReturnCoordinateKeyCheck parentSize chi target key = true ↔ levelFiniteFullReturnCoordinateKey key = target := by
  simp only [levelNativeFullReturnCoordinateKeyCheck, Bool.and_eq_true, decide_eq_true_eq, level_native_full_child_return_check]
  constructor
  · rintro ⟨entry, histogram, returned⟩
    apply Prod.ext
    · exact entry
    · apply Prod.ext
      · funext tag
        exact Fin.ext (histogram tag)
      · exact Fin.ext returned
  · intro same
    refine ⟨?_, ?_, congrArg (fun value => value.2.2.val) same⟩
    · change (levelFiniteFullReturnCoordinateKey key).1 = target.1
      exact congrArg Prod.fst same
    · intro tag
      exact congrArg (fun value => (value.2.1 tag).val) same

def levelRefinedNativeFullReturnCoordinateCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  levelRefinedNativeMarginal parentSize mu chi parentReturn (levelNativeFullReturnCoordinateKeyCheck parentSize chi target)

universe u
variable {V : Type u}

def LevelFullReturnCoordinateInputSelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (bipartiteOutDegree listing graph.val h, levelActualReturnShot graph.val ret h) = levelFiniteRefinedEntry target ∧
    LevelMarkedFullChildReturnSelection listing children ret (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph

theorem level_actual_native_full_return_coordinate_check (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelNativeFullReturnCoordinateKeyCheck (listing.elements.length - 1) (selectionSize listing.elements children) target
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = true ↔
        LevelFullReturnCoordinateInputSelection listing h children ret target graph := by
  rw [levelNativeFullReturnCoordinateKeyCheck, Bool.and_eq_true, decide_eq_true_eq,
    level_actual_native_full_child_return_check listing h seeds children ret]
  have lifted : levelLiftFiniteChildHistogram (listing.elements.length - 1) (fun tag => (target.2.1 tag).val) =
      levelFiniteRefinedHistogram target := rfl
  rw [lifted]
  constructor
  · rintro ⟨entry, selected⟩
    exact ⟨congrArg (fun value => (value.1.val, value.2)) entry, selected⟩
  · rintro ⟨entry, selected⟩
    exact ⟨Prod.ext (Fin.ext (congrArg (fun value : Nat × Bool => value.1) entry))
      (congrArg (fun value : Nat × Bool => value.2) entry), selected⟩

noncomputable def levelFullReturnCoordinateInputGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    LabelIso {graph : LevelMarkedFlatGraph V h seeds ret // LevelFullReturnCoordinateInputSelection listing h children ret target graph}
      (LevelMarkedSelectedKeyGraph listing h seeds children ret
        (levelNativeFullReturnCoordinateKeyCheck (listing.elements.length - 1) (selectionSize listing.elements children) target)) where
  forward := fun graph => ⟨graph.val,
    (level_actual_native_full_return_coordinate_check listing h seeds children ret target graph.val).mpr graph.property⟩
  backward := fun graph => ⟨graph.val,
    (level_actual_native_full_return_coordinate_check listing h seeds children ret target graph.val).mp graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_full_return_coordinate_input_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩ =
        levelRefinedNativeFullReturnCoordinateCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome target := by
  let labels := levelFullReturnCoordinateInputGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret target
  have counted := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩
    ⟨levelMarkedSelectedKeyGraphListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
      (levelNativeFullReturnCoordinateKeyCheck (listing.elements.length - 1) (selectionSize listing.elements children) target)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_marked_native_marginal_count listing colors _)

theorem level_refined_native_full_return_coordinate_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn target = 0 :=
  level_refined_native_marginal_invalid parentSize mu chi parentReturn _ invalid

end ReducibleFlow.Formal

