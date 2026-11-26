module

public import LNF.Reducible.SourceLnfCandidatePhase

public section

/-! Actual parent comprehension includes None before the two differences.
    Plain integer/None native scalar equality is modeled, without physical
    hash/iterator refinement. Every target is allocated by this source prefix. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfParentScalar (value : Value) : Prop := value = .none ∨ ∃ node, value = .integer node

@[expose] def sourceLnfSetValues (heap : Heap) (address : Nat) : Option (List Value) :=
  match heap address with | some (.set values) => some values | _ => none

@[expose] def sourceLnfParentContains (heap : Heap) (tree : Nat) (node : Int) : Option Bool := do
  let .reference dictionary ← readAttribute heap (.reference tree) "pred" | none
  sourceGraphKeyContains heap dictionary node

inductive SourceLnfParentAddRun (target : Nat) (value : Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | present {values : List Value} (typed : before.heap target = some (.set values))
      (unique : values.Nodup) (scalars : ∀ entry ∈ values, sourceLnfParentScalar entry)
      (scalar : sourceLnfParentScalar value) (member : value ∈ values) : SourceLnfParentAddRun target value before before
  | fresh {values next : List Value} (typed : before.heap target = some (.set values))
      (unique : values.Nodup) (scalars : ∀ entry ∈ values, sourceLnfParentScalar entry)
      (scalar : sourceLnfParentScalar value) (absent : value ∉ values) (enumeration : next.Perm (value :: values)) :
      SourceLnfParentAddRun target value before ⟨replaceObject before.heap target (.set next), before.owners⟩

theorem sourceLnfParentAddRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {target : Nat} {value : Value}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin target = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfParentAddRun target value before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | present => exact ⟨oldFrame, memory⟩
  | @fresh values next typed unique scalars scalar absent enumeration =>
    have frame : NonSetHeapFrame before.heap (replaceObject before.heap target (.set next)) := by
      intro address object read nonSet
      have different : address ≠ target := by
        intro same
        rw [same, typed] at read
        have equal : object = .set values := Option.some.inj read.symm
        rw [equal] at nonSet
        exact nonSet
      exact replaceObject_other _ _ _ _ different
    have originals : ExistingObjectFrame origin (replaceObject before.heap target (.set next)) := by
      intro address object read
      have different : address ≠ target := by intro same; rw [same, fresh] at read; cases read
      exact (replaceObject_other _ _ _ _ different).trans (oldFrame _ _ read)
    obtain ⟨entries, order, heads⟩ := memory.headsTyped
    obtain ⟨values, committed⟩ := memory.committedTyped
    exact ⟨originals, ⟨replaceObject_storageLive _ _ memory.live,
      memory.headsFresh, memory.committedFresh, memory.tupleFresh,
      memory.headsOwned, memory.committedOwned, memory.tupleOwned,
      ⟨entries, order, (frame _ _ heads trivial).trans heads⟩,
      ⟨values, (frame _ _ committed trivial).trans committed⟩,
      (frame _ _ memory.tupleTyped trivial).trans memory.tupleTyped⟩⟩

inductive SourceLnfParentCollectRun (tree parents : Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfParentCollectRun tree parents [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfParentContains before.heap tree node = some false)
      (tail : SourceLnfParentCollectRun tree parents rest before after) : SourceLnfParentCollectRun tree parents (node :: rest) before after
  | add {node : Int} {rest : List Int} {before middle after : OwnedHeap} {parent : Value}
      (guard : sourceLnfParentContains before.heap tree node = some true)
      (read : sourceTreeParentRead before.heap (.reference tree) (.integer node) = some parent)
      (add : SourceLnfParentAddRun parents parent before middle)
      (tail : SourceLnfParentCollectRun tree parents rest middle after) : SourceLnfParentCollectRun tree parents (node :: rest) before after

theorem sourceLnfParentCollectRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {tree parents : Nat} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin parents = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfParentCollectRun tree parents nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | skip guard tail ih => exact ih memory oldFrame
  | add guard read add tail ih =>
    have first := sourceLnfParentAddRun_protect memory fresh oldFrame add
    exact ih first.2 first.1

inductive SourceLnfSetDifferenceRun (left right target : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | difference {leftValues rightValues next : List Value} {after : OwnedHeap}
      (leftRead : sourceLnfSetValues before.heap left = some leftValues)
      (rightRead : sourceLnfSetValues before.heap right = some rightValues)
      (leftUnique : leftValues.Nodup) (rightUnique : rightValues.Nodup)
      (leftScalars : ∀ value ∈ leftValues, sourceLnfParentScalar value)
      (rightScalars : ∀ value ∈ rightValues, sourceLnfParentScalar value)
      (enumeration : next.Perm (leftValues.filter (fun value => decide (value ∉ rightValues))))
      (allocate : allocateOwned before target (.privateStorage 64) (.set next) = some after) :
      SourceLnfSetDifferenceRun left right target before after

theorem sourceLnfSetDifferenceRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {left right target : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfSetDifferenceRun left right target before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | difference leftRead rightRead leftUnique rightUnique leftScalars rightScalars enumeration allocate =>
    exact ⟨existingObjects_trans oldFrame (allocateOwned_existingObjects allocate), sourceLnfOverlayMemory_allocate memory allocate⟩

inductive SourceLnfParentsRun (tree moved : Nat) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | parents {nodes : List Int} {initial copied difference nilSet parents : Nat}
      {started collected copiedState subtracted withNil after : OwnedHeap}
      (enumerate : deletionSetInts before.heap (.reference moved) = some nodes)
      (allocate : allocateOwned before initial (.privateStorage 63) (.set []) = some started)
      (collect : SourceLnfParentCollectRun tree initial nodes started collected)
      (copy : SourceLnfSetCopyRun moved copied collected copiedState)
      (subtractMoved : SourceLnfSetDifferenceRun initial copied difference copiedState subtracted)
      (nilAllocate : allocateOwned subtracted nilSet (.privateStorage 65) (.set [.none]) = some withNil)
      (subtractNone : SourceLnfSetDifferenceRun difference nilSet parents withNil after) : SourceLnfParentsRun tree moved before parents after

theorem sourceLnfParentsRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {tree moved parents : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfParentsRun tree moved before parents after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | parents enumerate allocate collect copy subtractMoved nilAllocate subtractNone =>
    have first := sourceLnfParentCollectRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (sourceAllocation_originalFresh oldFrame allocate) (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) collect
    have second := sourceLnfSetCopyRun_protect first.2 first.1 copy
    have third := sourceLnfSetDifferenceRun_protect second.2.1 second.1 subtractMoved
    exact sourceLnfSetDifferenceRun_protect (sourceLnfOverlayMemory_allocate third.2 nilAllocate)
      (existingObjects_trans third.1 (allocateOwned_existingObjects nilAllocate)) subtractNone

theorem sourceLnfParentsRun_set {before after : OwnedHeap} {tree moved parents : Nat}
    (run : SourceLnfParentsRun tree moved before parents after) : ∃ values, after.heap parents = some (.set values) := by
  cases run with
  | parents enumerate allocate collect copy subtractMoved nilAllocate subtractNone =>
    cases subtractNone with
    | difference leftRead rightRead leftUnique rightUnique leftScalars rightScalars enumeration allocate =>
      exact ⟨_, (allocateOwned_new_role allocate).2⟩

@[expose] def sourceLnfParentSetOrigin (parents : Nat) (values : List Value) : Heap :=
  fun address => if address = parents then some (.set values) else none

theorem sourceLnfOverlayMemory_parentOrigin {origin : Heap} {state : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {parents : Nat} {values : List Value} (memory : SourceLnfOverlayMemory origin state layout)
    (typed : state.heap parents = some (.set values)) :
    SourceLnfOverlayMemory (sourceLnfParentSetOrigin parents values) state layout ∧
      ExistingObjectFrame (sourceLnfParentSetOrigin parents values) state.heap := by
  obtain ⟨entries, order, heads⟩ := memory.headsTyped
  obtain ⟨committedValues, committed⟩ := memory.committedTyped
  have headsDifferent : layout.heads ≠ parents := by intro same; rw [same, typed] at heads; cases heads
  have committedDifferent : layout.committed ≠ parents := by intro same; rw [same, typed] at committed; cases committed
  have tupleDifferent : layout.tuple ≠ parents := by
    intro same
    have tuple := memory.tupleTyped
    rw [same, typed] at tuple
    cases tuple
  refine ⟨⟨memory.live, by simp [sourceLnfParentSetOrigin, headsDifferent],
    by simp [sourceLnfParentSetOrigin, committedDifferent], by simp [sourceLnfParentSetOrigin, tupleDifferent],
    memory.headsOwned, memory.committedOwned, memory.tupleOwned, memory.headsTyped, memory.committedTyped, memory.tupleTyped⟩, ?_⟩
  intro address object read
  by_cases same : address = parents
  · subst address
    simpa [sourceLnfParentSetOrigin] using typed
  · simp [sourceLnfParentSetOrigin, same] at read

end LNF.Reducible.DfsD3
