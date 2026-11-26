module
public import LevelFullChildHistogramKeys

@[expose] public section

/-! The genuine native FULL child-degree/shot marginal counts the entire
ORIGINAL selected graph family, retaining every tag and literal return count. -/
namespace ReducibleFlow.Formal

def levelNativeFullChildReturnCheck (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  ((levelBoundedDegreeShotListing parentSize).elements.all
    (fun tag => decide (levelFiniteFullChildHistogram key tag = wanted tag))) && decide (key.2.2.val = returnIn)

theorem level_native_full_child_return_check (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) :
    levelNativeFullChildReturnCheck parentSize chi wanted returnIn key = true ↔
      (∀ tag, levelFiniteFullChildHistogram key tag = wanted tag) ∧ key.2.2.val = returnIn := by
  simp only [levelNativeFullChildReturnCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨histogram, returned⟩
    exact ⟨fun tag => histogram tag ((levelBoundedDegreeShotListing parentSize).complete tag), returned⟩
  · rintro ⟨histogram, returned⟩
    exact ⟨fun tag _ => histogram tag, returned⟩

def levelRefinedNativeFullChildReturnMarginal (parentSize mu chi : Nat) (parentReturn : Bool)
    (wanted : LevelBoundedDegreeShot parentSize → Nat) (returnIn : Nat) : Nat :=
  levelRefinedNativeMarginal parentSize mu chi parentReturn (levelNativeFullChildReturnCheck parentSize chi wanted returnIn)

universe u
variable {V : Type u}

def LevelMarkedFullChildReturnSelection (listing : FiniteListing V) (children : V → Prop) (ret : Option V)
    (wanted : (Nat × Bool) → Nat) (returnIn : Nat) {h : V} {seeds : V → Prop}
    (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (∀ tag, levelActualFullChildKeyHistogram listing graph.val ret children tag = wanted tag) ∧
    levelActualReturnInDegree listing graph.val ret = returnIn

theorem level_actual_native_full_child_return_check (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat)
    (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelNativeFullChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = true ↔
        LevelMarkedFullChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn graph := by
  rw [level_native_full_child_return_check]
  simp only [level_actual_finite_full_child_histogram]
  change (∀ tag : LevelBoundedDegreeShot (listing.elements.length - 1),
    levelActualFullChildKeyHistogram listing graph.val ret children (tag.1.val, tag.2) = wanted tag) ∧
      levelActualReturnInDegree listing graph.val ret = returnIn ↔ _
  constructor
  · rintro ⟨histogram, returned⟩
    refine ⟨?_, returned⟩
    intro tag
    by_cases inside : tag.1 ≤ listing.elements.length - 1
    · rw [levelLiftFiniteChildHistogram, dite_eq_left inside]
      exact histogram (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)
    · rw [level_loopless_full_child_histogram_support listing graph.val graph.property.loopless ret children tag (by omega),
        levelLiftFiniteChildHistogram, dite_eq_right inside]
  · rintro ⟨histogram, returned⟩
    refine ⟨?_, returned⟩
    intro tag
    have same := histogram (tag.1.val, tag.2)
    rw [levelLiftFiniteChildHistogram, dite_eq_left (Nat.le_of_lt_succ tag.1.isLt)] at same
    exact same

noncomputable def levelMarkedFullChildReturnGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat) :
    LabelIso
      {graph : LevelMarkedFlatGraph V h seeds ret // LevelMarkedFullChildReturnSelection listing children ret
        (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn graph}
      (LevelMarkedSelectedKeyGraph listing h seeds children ret
        (levelNativeFullChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn)) where
  forward := fun graph => ⟨graph.val, (level_actual_native_full_child_return_check listing h seeds children ret wanted returnIn graph.val).mpr graph.property⟩
  backward := fun graph => ⟨graph.val, (level_actual_native_full_child_return_check listing h seeds children ret wanted returnIn graph.val).mp graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_marked_native_full_child_return_marginal_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedFullChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn)⟩ =
        levelRefinedNativeFullChildReturnMarginal (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome wanted returnIn := by
  let labels := levelMarkedFullChildReturnGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret wanted returnIn
  have families := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedFullChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn)⟩
    ⟨levelMarkedSelectedKeyGraphListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
      (levelNativeFullChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact families.trans (level_marked_native_marginal_count listing colors _)

end ReducibleFlow.Formal

