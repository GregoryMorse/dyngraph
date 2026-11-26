module

public import LNF.Reducible.SourceDfsTreeAttributes

public section

/-! Tree field ownership is constructed by literal fresh RHS objects and actual
    attribute assignments. Unassigned optional fields have no fake reference.
    New owners/typed instance are outputs, not after-state certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def treePointerFieldRole (name : String) : Option StorageRole :=
  if name = "succ" then some .childDictionary else if name = "pred" then some .parentDictionary else
  if name = "level" then some .levelDictionary else if name = "root_succ" then some .rootChildren else none

structure TreeFieldRegistry (state : OwnedHeap) (tree : Nat) : Prop where
  owned : state.owners tree = some .treeAttributes
  attributes : ∃ entries order, state.heap tree = some (.attributes entries order)
  fields : ∀ name role, treePointerFieldRole name = some role →
    FieldStorageOwner state.owners state.heap (.reference tree) name role

theorem treeFieldRegistry_empty {before after : OwnedHeap} {tree : Nat}
    (run : allocateOwned before tree .treeAttributes (.attributes (fun _ => none) []) = some after) :
    TreeFieldRegistry after tree := by
  obtain ⟨owned, heap⟩ := allocateOwned_new_role run
  refine ⟨owned, ⟨_, [], heap⟩, ?_⟩
  intro name role declared receiver read
  simp [readAttribute, heap] at read

theorem treeFieldRegistry_allocate {before after : OwnedHeap} {tree address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree)
    (run : allocateOwned before address role object = some after) : TreeFieldRegistry after tree := by
  have treeFrame := allocateOwned_old_frame live registry.owned run
  obtain ⟨entries, order, typed⟩ := registry.attributes
  refine ⟨treeFrame.2.trans registry.owned, ⟨entries, order, treeFrame.1.trans typed⟩, ?_⟩
  intro name role declared receiver read
  have oldRead : readAttribute before.heap (.reference tree) name = some receiver := by
    simpa only [readAttribute, treeFrame.1] using read
  obtain ⟨address, equal, owned⟩ := registry.fields name role declared receiver oldRead
  exact ⟨address, equal, (allocateOwned_old_frame live owned run).2.trans owned⟩

theorem treeFieldRegistry_assign {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (registry : TreeFieldRegistry before tree)
    (assigned : ∀ role, treePointerFieldRole name = some role → ∃ address, value = .reference address ∧ before.owners address = some role)
    (run : ownedTreeAttributeAssign before tree name value = some after) : TreeFieldRegistry after tree := by
  obtain ⟨entries, order, typed⟩ := registry.attributes
  have actual := ownedTreeAttributeAssign_heapRun run
  have heap := treeAttributeAssign_result typed actual
  have owners := ownedTreeAttributeAssign_owners run
  refine ⟨by simpa [owners] using registry.owned,
    ⟨(fun current => if current = name then some value else entries current),
      (if entries name = none then order ++ [name] else order), by simp [heap, replaceObject]⟩, ?_⟩
  intro current role declared receiver read
  have fieldRead := treeAttributeAssign_read (current := current) typed actual
  rw [fieldRead] at read
  by_cases selected : current = name
  · subst current
    obtain ⟨address, equal, owned⟩ := assigned role declared
    have same : value = receiver := by simpa using read
    exact ⟨address, same.symm.trans equal, by simpa [owners] using owned⟩
  · have oldRead : readAttribute before.heap (.reference tree) current = some receiver := by
      simpa [selected, readAttribute, typed] using read
    obtain ⟨address, equal, owned⟩ := registry.fields current role declared receiver oldRead
    exact ⟨address, equal, by simpa [owners] using owned⟩

theorem treeFieldRegistry_scalar {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (registry : TreeFieldRegistry before tree) (scalar : treePointerFieldRole name = none)
    (run : ownedTreeAttributeAssign before tree name value = some after) : TreeFieldRegistry after tree := by
  apply treeFieldRegistry_assign registry _ run
  intro role declared
  rw [scalar] at declared
  cases declared

theorem treeFieldRegistry_pointer {before after : OwnedHeap} {tree address : Nat} {name : String} {role : StorageRole}
    (registry : TreeFieldRegistry before tree) (declared : treePointerFieldRole name = some role)
    (owned : before.owners address = some role)
    (run : ownedTreeAttributeAssign before tree name (.reference address) = some after) : TreeFieldRegistry after tree := by
  apply treeFieldRegistry_assign registry _ run
  intro current same
  have equal : role = current := Option.some.inj (declared.symm.trans same)
  exact ⟨address, rfl, by simpa [equal] using owned⟩

theorem treeFieldRegistry_sourceFields {state : OwnedHeap} {tree : Nat} (registry : TreeFieldRegistry state tree) :
    FieldStorageOwner state.owners state.heap (.reference tree) "succ" .childDictionary ∧
      FieldStorageOwner state.owners state.heap (.reference tree) "pred" .parentDictionary ∧
      FieldStorageOwner state.owners state.heap (.reference tree) "level" .levelDictionary ∧
      FieldStorageOwner state.owners state.heap (.reference tree) "root_succ" .rootChildren :=
  ⟨registry.fields _ _ (by decide), registry.fields _ _ (by decide), registry.fields _ _ (by decide), registry.fields _ _ (by decide)⟩

end LNF.Reducible.DfsD3
