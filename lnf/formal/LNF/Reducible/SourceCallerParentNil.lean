module

public import LNF.Reducible.SourceCallerDictionaryTypeHistory

public section

/-! Nil VALUES in actual parent dictionaries. This deliberately permits the
    virtual-root None value; dictionary typing alone gives no such semantics. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def ParentNilContents (heap : Heap) (address : Nat) (root : Int) : Prop :=
  ∃ entries order, heap address = some (.dictionary entries order) ∧
    entries root = some .none ∧ ∀ key, entries key = some .none → key = root

theorem parentNilContents_existingFrame {heap after : Heap} {address : Nat} {root : Int}
    (before : ParentNilContents heap address root) (frame : ExistingObjectFrame heap after) :
    ParentNilContents after address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  exact ⟨entries,order,(frame _ _ typed).trans typed,anchor,onlyRoot⟩

theorem parentNilContents_read {heap : Heap} {address : Nat} {root : Int}
    (before : ParentNilContents heap address root) :
    readSubscript heap (.reference address) (.integer root) = some .none ∧
    ∀ key, readSubscript heap (.reference address) (.integer key) = some .none → key = root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  refine ⟨?_,?_⟩
  · simpa [readSubscript,typed] using anchor
  · intro key read
    apply onlyRoot key
    simpa [readSubscript,typed] using read

theorem parentNilContents_write {heap after : Heap} {address : Nat} {root key : Int} {value : Value}
    (before : ParentNilContents heap address root) (different : key ≠ root) (nonnull : value ≠ .none)
    (run : dictionaryWrite heap (.reference address) key value = some after) : ParentNilContents after address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  refine ⟨(fun index => if index = key then some value else entries index),
    (if entries key = none then order ++ [key] else order),
    dictionaryWrite_dictionary _ _ _ _ _ _ _ typed run,?_,?_⟩
  · simp [Ne.symm different,anchor]
  · intro index nilRead
    by_cases same : index = key
    · simp [same] at nilRead
      exact False.elim (nonnull nilRead)
    · apply onlyRoot index
      simpa [same] using nilRead

theorem parentNilContents_array {heap after : Heap} {address : Nat} {root : Int}
    (before : ParentNilContents heap address root) (run : ArrayMutation heap after) : ParentNilContents after address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  exact ⟨entries,order,(arrayMutation_dictionary _ _ run _ _ _ typed).trans typed,anchor,onlyRoot⟩

theorem sourceTreeConstructor_parentNil {before after : OwnedHeap} {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (run : SourceTreeConstructorRun layout root check depth before after) : ParentNilContents after.heap layout.parents root := by
  refine ⟨(fun key => if key = root then some .none else none),[root],(sourceTreeConstructor_payloads run).2.2.1,?_,?_⟩
  · simp
  · intro key read
    by_cases same : key = root
    · exact same
    · simp [same] at read

theorem sourceInitDfs_parentNil {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse before after) : ParentNilContents after.heap layout.parents 0 := by
  cases run with
  | initializeRun tree clock => exact parentNilContents_existingFrame (sourceTreeConstructor_parentNil tree) (sourceInitClock_existingFrame clock)

theorem parentNilContents_fresh_notRoot {heap : Heap} {address : Nat} {root key : Int}
    (before : ParentNilContents heap address root)
    (absent : readSubscript heap (.reference address) (.integer key) = none) : key ≠ root := by
  intro same
  subst key
  rw [(parentNilContents_read before).1] at absent
  cases absent

universe u
variable {N : Type u}

theorem parentNilContents_decoded {heap : Heap} {address : Nat} {root : N} {label : N → Int} {parent : N → Option N}
    (injective : Function.Injective label) (before : ParentNilContents heap address (label root))
    (reads : ∀ node, readSubscript heap (.reference address) (.integer (label node)) = some (sourceNodeValue label (parent node))) :
    parent root = none ∧ ∀ node, parent node = none → node = root := by
  refine ⟨?_,?_⟩
  · have equal := (reads root).symm.trans (parentNilContents_read before).1
    cases actual : parent root with
    | none => rfl
    | some node => simp [actual,sourceNodeValue] at equal
  · intro node nilParent
    apply injective
    apply (parentNilContents_read before).2 (label node)
    simpa [nilParent,sourceNodeValue] using reads node

end LNF.Reducible.DfsD3
