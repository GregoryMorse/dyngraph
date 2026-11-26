module
public import LevelNativeNamedChildCoefficients

@[expose] public section

/-! Native named-child coefficients count the ORIGINAL direct per-child
FULL degree/shot and literal return getters, not a proxy word predicate. -/
namespace ReducibleFlow.Formal

def LevelCanonicalNamedChildSelection (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) : Prop :=
  (∀ child, (bipartiteOutDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
    (levelNumericChildVertex parentSize mu chi parentReturn child),
      levelActualReturnShot graph.val (levelNumericInputReturn parentSize mu chi parentReturn)
        (levelNumericChildVertex parentSize mu chi parentReturn child)) = ((word child).1.val, (word child).2)) ∧
    levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
      (levelNumericInputReturn parentSize mu chi parentReturn) = returnIn

theorem level_canonical_named_child_getters (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat)
    (graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn) :
    LevelCanonicalNamedChildSelection parentSize mu chi parentReturn word returnIn graph ↔
      levelCanonicalChildDegreeWord parentSize mu chi parentReturn guard graph = word ∧
        levelActualReturnInDegree (levelNumericInputListing parentSize mu chi parentReturn) graph.val
          (levelNumericInputReturn parentSize mu chi parentReturn) = returnIn := by
  constructor
  · rintro ⟨keys, returned⟩
    refine ⟨?_, returned⟩
    funext child
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun key : Nat × Bool => key.1) (keys child)
    · exact congrArg (fun key : Nat × Bool => key.2) (keys child)
  · rintro ⟨same, returned⟩
    refine ⟨?_, returned⟩
    intro child
    exact congrArg (fun key : LevelBoundedDegreeShot parentSize => (key.1.val, key.2)) (congrFun same child)

def levelCanonicalNamedChildGetterLabels (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    LabelIso {graph : LevelCanonicalChildWordGraph parentSize mu chi parentReturn //
      LevelCanonicalNamedChildSelection parentSize mu chi parentReturn word returnIn graph}
      (LevelCanonicalChildWordFiber parentSize mu chi parentReturn guard word returnIn) where
  forward := fun graph => ⟨graph.val, (level_canonical_named_child_getters parentSize mu chi parentReturn guard word returnIn graph.val).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_canonical_named_child_getters parentSize mu chi parentReturn guard word returnIn graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_native_named_child_source_count (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
        (levelNumericInputEntry parentSize mu chi parentReturn)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn parentSize mu chi parentReturn))
      (LevelCanonicalNamedChildSelection parentSize mu chi parentReturn word returnIn)⟩ =
        levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn := by
  let labels := levelCanonicalNamedChildGetterLabels parentSize mu chi parentReturn guard word returnIn
  have counted := cardinality_bijection
    ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
        (levelNumericInputEntry parentSize mu chi parentReturn)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn parentSize mu chi parentReturn))
      (LevelCanonicalNamedChildSelection parentSize mu chi parentReturn word returnIn)⟩
    ⟨levelCanonicalChildWordFiberListing parentSize mu chi parentReturn guard word returnIn⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_refined_native_named_child_correct parentSize mu chi parentReturn guard word returnIn).symm

end ReducibleFlow.Formal

