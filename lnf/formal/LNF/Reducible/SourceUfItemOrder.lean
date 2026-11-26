module

public import LNF.Reducible.SourceUfDepthMode

public section

/-! Necessary native attribute-order invariant for whole original UF items.
Actual writes overwrite present parent/rank fields, so they append no keys. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def UfItemAttributeShape (heap : Heap) (item : Nat) (order : List String) : Prop :=
  ∃ fields, heap item = some (.attributes fields order) ∧
    fields "parent" ≠ none ∧ fields "rank" ≠ none

theorem ufAttributeAssign_itemShape {before after : OwnedHeap} {item receiver : Nat}
    {order : List String} {name : String} {value : Value}
    (shape : UfItemAttributeShape before.heap item order)
    (named : name = "parent" ∨ name = "rank")
    (run : ownedTreeAttributeAssign before receiver name value = some after) :
    UfItemAttributeShape after.heap item order := by
  obtain ⟨fields,typed,parentPresent,rankPresent⟩ := shape
  by_cases same : item = receiver
  · subst receiver
    have present : fields name ≠ none := by
      rcases named with parent | rank
      · simpa only [parent] using parentPresent
      · simpa only [rank] using rankPresent
    rw [treeAttributeAssign_result typed (ownedTreeAttributeAssign_heapRun run)]
    refine ⟨(fun current => if current = name then some value else fields current),?_,?_,?_⟩
    · simpa only [if_neg present] using replaceObject_at before.heap item
        (.attributes (fun current => if current = name then some value else fields current) order)
    · by_cases current : "parent" = name <;> simp only [current,ite_true,ite_false]
      · intro h; cases h
      · exact parentPresent
    · by_cases current : "rank" = name <;> simp only [current,ite_true,ite_false]
      · intro h; cases h
      · exact rankPresent
  · exact ⟨fields,(ufAttributeAssign_other same run).trans typed,parentPresent,rankPresent⟩

theorem sourceUfOperations_itemShape {before after : OwnedHeap} {item : Nat} {order : List String}
    (shape : UfItemAttributeShape before.heap item order)
    (run : SourceUfOperationsRun before after) : UfItemAttributeShape after.heap item order := by
  have compressionShape : ∀ {a b : OwnedHeap} {root cursor : Nat},
      SourceOfflineDsuCompressionRun root cursor a b →
      UfItemAttributeShape a.heap item order → UfItemAttributeShape b.heap item order := by
    intro a b root cursor compression
    induction compression with
    | done => exact fun current => current
    | next read guard assignmentRead write tail ih =>
      intro current
      exact ih (ufAttributeAssign_itemShape current (Or.inl rfl) write)
  have internalShape : ∀ {a b : OwnedHeap} {cursor root : Nat},
      SourceOfflineDsuFindInternalRun cursor a root b →
      UfItemAttributeShape a.heap item order → UfItemAttributeShape b.heap item order := by
    intro a b cursor root internal current
    cases internal with
    | find walk compression => exact compressionShape compression current
  have findShape : ∀ {a b : OwnedHeap} {self : Nat} {key value : Int},
      SourceOfflineDsuFindRun self key a value b →
      UfItemAttributeShape a.heap item order → UfItemAttributeShape b.heap item order := by
    intro a b self key value find current
    cases find with
    | find lookup internal valueRead => exact internalShape internal current
  have linkShape : ∀ {a b : OwnedHeap} {root1 root2 : Nat},
      SourceOfflineDsuOrderedLinkRun root1 root2 a b →
      UfItemAttributeShape a.heap item order → UfItemAttributeShape b.heap item order := by
    intro a b root1 root2 link current
    cases link with
    | same => exact current
    | different guard parent rank1Read rank2Read ranks =>
      exact ufAttributeAssign_itemShape current (Or.inl rfl) parent
    | equal guard parent rank1Read rank2Read ranks increment =>
      exact ufAttributeAssign_itemShape (ufAttributeAssign_itemShape current (Or.inl rfl) parent)
        (Or.inr rfl) increment
  have unionShape : ∀ {a b : OwnedHeap} {self : Nat} {key1 key2 : Int},
      SourceOfflineDsuOrderedUnionRun self key1 key2 a b →
      UfItemAttributeShape a.heap item order → UfItemAttributeShape b.heap item order := by
    intro a b self key1 key2 union current
    cases union with
    | union lookup1 lookup2 find1 find2 link =>
      exact linkShape link (internalShape find2 (internalShape find1 current))
  induction run with
  | done => exact shape
  | find head tail ih => exact ih (findShape head shape)
  | union head tail ih => exact ih (unionShape head shape)

theorem sourceUfRestoreValuesLoop_itemShape {before after : OwnedHeap} {item : Nat}
    {order : List String} {values : List Value}
    (shape : UfItemAttributeShape before.heap item order)
    (run : SourceUfRestoreValuesLoop values before after) : UfItemAttributeShape after.heap item order := by
  induction run with
  | done => exact shape
  | next reference head tail ih =>
    cases head with
    | restore itemRead parentRead rankRead parentWrite rankWrite =>
      exact ih (ufAttributeAssign_itemShape (ufAttributeAssign_itemShape shape (Or.inl rfl) parentWrite)
        (Or.inr rfl) rankWrite)

end LNF.Reducible.DfsD3
