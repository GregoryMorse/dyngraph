module

public import LNF.Reducible.SourceDfsCaptureRestoreCurrentMemory
import LNF.Reducible.SourceDfsCallerOptionalRollback

public section

/-! Actual native set edits preserve integer-only contents. Reconstruct the
current semantic enumeration from final sets and saved edge membership;
no equality of pre/post native set order or inverse-label oracle is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

private theorem integerSet_replace {heap : Heap} {address receiver : Nat} {next : List Int}
    (typed : ∃ values : List Int, heap address = some (.set (values.map Value.integer))) :
    ∃ values : List Int, replaceObject heap receiver (.set (next.map Value.integer)) address =
      some (.set (values.map Value.integer)) := by
  by_cases same : address = receiver
  · subst address
    exact ⟨next, replaceObject_at _ _ _⟩
  · obtain ⟨values, read⟩ := typed
    exact ⟨values, (replaceObject_other _ _ _ _ same).trans read⟩

theorem nativeIntegerSet_afterNativeEdit {heap after : Heap} {address : Nat} {receiver : Value}
    {method : NativeGraphSetMethod} {value : Int}
    (typed : ∃ values : List Int, heap address = some (.set (values.map Value.integer)))
    (run : SourceNativeGraphSetRun method heap receiver value after) :
    ∃ values : List Int, after address = some (.set (values.map Value.integer)) := by
  cases run with
  | addPresent => exact typed
  | addFresh => exact integerSet_replace typed
  | removePresent => exact integerSet_replace typed
  | discardAbsent => exact typed
  | discardPresent => exact integerSet_replace typed

theorem sourceCallerEdgeRun_integerSet {before after : OwnedHeap} {address succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (typed : ∃ values : List Int, before.heap address = some (.set (values.map Value.integer)))
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    ∃ values : List Int, after.heap address = some (.set (values.map Value.integer)) := by
  cases run with
  | edit _ first _ second =>
    exact nativeIntegerSet_afterNativeEdit (nativeIntegerSet_afterNativeEdit typed first) second

private theorem semanticEnumeration (label : N → Int) (root : N) (values : List Int)
    (preimages : ∀ value ∈ values, ∃ node, label node = value ∧ node ≠ root) :
    ∃ nodes : List N, encodeNodes label nodes = values.map Value.integer ∧
      ∀ node ∈ nodes, node ≠ root := by
  induction values with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons value values ih =>
    obtain ⟨node, same, real⟩ := preimages value (by simp)
    obtain ⟨tail, encoded, allReal⟩ := ih (fun value member => preimages value (by simp [member]))
    refine ⟨node :: tail, ?_, ?_⟩
    · simp only [encodeNodes, List.map_cons] at encoded ⊢
      rw [same, encoded]
    · intro child member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact real
      · exact allReal child member

theorem graphSourceMemory_reordered {before after : OwnedHeap} {layout : GraphSourceLayout N}
    {root : N} {successors : N → List N}
    (memory : GraphSourceMemory before layout root successors)
    (registry : GraphCellRegistry after layout.dictionary)
    (dictionaryFrame : after.heap layout.dictionary = before.heap layout.dictionary)
    (members : ∀ address, before.owners address = some graphSuccessorRole →
      nativeSetMembers after.heap address = nativeSetMembers before.heap address)
    (integerSets : ∀ node, node ≠ root → ∃ values : List Int,
      after.heap (layout.cell node) = some (.set (values.map Value.integer))) :
    ∃ current : N → List N, GraphSourceMemory after layout root current ∧
      ∀ node, node ≠ root → ∀ child, child ∈ current node ↔ child ∈ successors node := by
  classical
  have cellReads : ∀ node, node ≠ root →
      readSubscript after.heap (.reference layout.dictionary) (.integer (layout.label node)) = some (.reference (layout.cell node)) := by
    intro node real
    simpa only [readSubscript, dictionaryFrame] using memory.cellRead node real
  have rows : ∀ node, node ≠ root → ∃ children : List N,
      after.heap (layout.cell node) = some (.set (encodeNodes layout.label children)) ∧
      ∀ child ∈ children, child ≠ root := by
    intro node real
    obtain ⟨values, typed⟩ := integerSets node real
    have preimages : ∀ candidate ∈ values, ∃ child, layout.label child = candidate ∧ child ≠ root := by
      intro candidate member
      have native : nativeSetMembers after.heap (layout.cell node) candidate := by
        simp [nativeSetMembers, nativeIntSetContains, typed, member]
      rw [members _ (memory.setsOwned node real)] at native
      have encoded : .integer candidate ∈ encodeNodes layout.label (successors node) := by
        simpa [nativeSetMembers, nativeIntSetContains, memory.sets node real] using native
      obtain ⟨child, inside, same⟩ := List.mem_map.mp encoded
      exact ⟨child, Value.integer.inj same, memory.realChildren node real child inside⟩
    obtain ⟨children, encoded, realChildren⟩ := semanticEnumeration layout.label root values preimages
    exact ⟨children, by rw [encoded]; exact typed, realChildren⟩
  let current : N → List N := fun node => if real : node = root then [] else Classical.choose (rows node real)
  have sets : ∀ node, node ≠ root → after.heap (layout.cell node) = some (.set (encodeNodes layout.label (current node))) := by
    intro node real
    simpa only [current, dif_neg real] using (Classical.choose_spec (rows node real)).1
  refine ⟨current, ⟨registry.owned, registry.typed, cellReads, sets, ?_, ?_⟩, ?_⟩
  · intro node real
    obtain ⟨address, values, reference, owned, typed⟩ := registry.cells _ _ (cellReads node real)
    have same : layout.cell node = address := Value.reference.inj reference
    simpa only [same] using owned
  · intro node real child member
    have inside : child ∈ Classical.choose (rows node real) := by simpa only [current, dif_neg real] using member
    exact (Classical.choose_spec (rows node real)).2 child inside
  · intro node real child
    have equivalence : nativeSetMembers after.heap (layout.cell node) (layout.label child) ↔
        nativeSetMembers before.heap (layout.cell node) (layout.label child) := by
      rw [members _ (memory.setsOwned node real)]
    simpa [nativeSetMembers, nativeIntSetContains, sets node real, memory.sets node real,
      encodeNodes_member layout.label layout.injective] using equivalence

end LNF.Reducible.DfsD3
