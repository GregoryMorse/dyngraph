module
public import LevelNativeChildReturnChecks

@[expose] public section

/-! Native marginal checks read the ENTIRE ORIGINAL child histogram and
full physical-return getter. BOTH selected-family maps preserve every graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelMarkedChildReturnSelection (listing : FiniteListing V) (children : V → Prop) (ret : Option V)
    (wanted : (Nat × Bool) → Nat) (returnIn : Nat) {h : V} {seeds : V → Prop}
    (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (∀ tag, levelActualChildKeyHistogram listing graph.val ret children tag = wanted tag) ∧
    levelActualReturnInDegree listing graph.val ret = returnIn

theorem level_actual_native_child_return_check (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat)
    (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelNativeChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = true ↔
        LevelMarkedChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn graph := by
  rw [level_native_child_return_check_lift]
  simp only [level_actual_finite_refined_histogram, level_actual_finite_refined_return, LevelMarkedChildReturnSelection]

noncomputable def levelMarkedChildReturnGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat) :
    LabelIso
      {graph : LevelMarkedFlatGraph V h seeds ret // LevelMarkedChildReturnSelection listing children ret
        (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn graph}
      (LevelMarkedSelectedKeyGraph listing h seeds children ret
        (levelNativeChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn)) where
  forward := fun graph => ⟨graph.val, (level_actual_native_child_return_check listing h seeds children ret wanted returnIn graph.val).mpr graph.property⟩
  backward := fun graph => ⟨graph.val, (level_actual_native_child_return_check listing h seeds children ret wanted returnIn graph.val).mp graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_marked_native_child_return_marginal_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (wanted : LevelBoundedDegreeShot (listing.elements.length - 1) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn)⟩ =
        levelRefinedNativeChildReturnMarginal (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome wanted returnIn := by
  let labels := levelMarkedChildReturnGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret wanted returnIn
  have families := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedChildReturnSelection listing children ret (levelLiftFiniteChildHistogram (listing.elements.length - 1) wanted) returnIn)⟩
    ⟨levelMarkedSelectedKeyGraphListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
      (levelNativeChildReturnCheck (listing.elements.length - 1) (selectionSize listing.elements children) wanted returnIn)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact families.trans (level_marked_native_marginal_count listing colors _)

end ReducibleFlow.Formal

