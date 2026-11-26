module

public import LNF.Reducible.SourceDeletionSubtreeSelectorDomain
import LNF.Reducible.SourceCallerFreshGraphSetData

public section

/-! Actual non-set primitives protect every existing set by object kind.
    Subset composition records actual native removals; generic set history
    does not establish this property. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def SetObjectFrame (before after : Heap) : Prop :=
  ∀ address values, before address = some (.set values) → after address = before address

@[expose] def DeletionVcSubset (before after : Heap) (vc : Nat) : Prop :=
  ∀ values, before vc = some (.set values) → ∃ next,
    after vc = some (.set next) ∧ ∀ value ∈ next, value ∈ values

theorem setObjectFrame_trans {before middle after : Heap}
    (first : SetObjectFrame before middle) (second : SetObjectFrame middle after) : SetObjectFrame before after := by
  intro address values typed
  have keep := first address values typed
  exact (second address values (keep.trans typed)).trans keep

theorem deletionVcSubset_trans {before middle after : Heap} {vc : Nat}
    (first : DeletionVcSubset before middle vc) (second : DeletionVcSubset middle after vc) : DeletionVcSubset before after vc := by
  intro values typed
  obtain ⟨next,nextTyped,subset⟩ := first values typed
  obtain ⟨final,finalTyped,remaining⟩ := second next nextTyped
  exact ⟨final,finalTyped,fun value member => subset value (remaining value member)⟩

theorem deletionVcSubset_ofFrame {before after : Heap} {vc : Nat}
    (frame : SetObjectFrame before after) : DeletionVcSubset before after vc :=
  fun values typed => ⟨values,(frame vc values typed).trans typed,fun _ member => member⟩

theorem allocateOwned_setObjectFrame {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (run : allocateOwned before address role object = some after) : SetObjectFrame before.heap after.heap :=
  fun location values typed => allocateOwned_existingObjects run location _ typed

theorem arrayMutation_setObjectFrame {before after : Heap}
    (run : ArrayMutation before after) : SetObjectFrame before after := by
  intro address values typed
  cases run with
  | change array => exact replaceObject_other _ _ _ _ (by intro same; rw [same,array] at typed; cases typed)

theorem dictionaryMutation_setFrame {before after : Heap}
    (run : DictionaryMutation before after) : SetObjectFrame before after :=
  fun _ _ typed => dictionaryMutation_setObjectFrame typed run

theorem stringKeyWrite_setFrame {before after : Heap} {frame : Nat} {name : String} {value : Value}
    (run : stringKeyWrite before (.reference frame) name value = some after) : SetObjectFrame before after :=
  fun _ _ typed => stringKeyWrite_setObjectFrame typed run

theorem visitedInsert_otherSetFrame {before after : Heap} {visited address : Nat} {value : Value}
    (different : address ≠ visited) (run : visitedInsert before (.reference visited) value = some after) :
    after address = before address := by
  cases typed : before visited <;> simp [visitedInsert,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  by_cases member : value ∈ values
  · have equal : after = before := by simpa [member] using run.symm
    rw [equal]
  · have equal : after = replaceObject before visited (.set (value :: values)) := by simpa [member] using run.symm
    rw [equal]
    exact replaceObject_other _ _ _ _ different

theorem sourceNativeGraphSetRun_vcSubset {before after : Heap} {vc : Nat} {value : Int} {method : NativeGraphSetMethod}
    (noAdd : method ≠ .add) (run : SourceNativeGraphSetRun method before (.reference vc) value after) :
    DeletionVcSubset before after vc := by
  intro values typed
  obtain ⟨actual,previous,current,reference,beforeTyped,afterTyped,pu,cu,membership⟩ := sourceNativeGraphSetRun_membership run
  have same : vc = actual := Value.reference.inj reference
  subst actual
  have encoded : previous.map Value.integer = values := Object.set.inj (Option.some.inj (beforeTyped.symm.trans typed))
  refine ⟨current.map Value.integer,afterTyped,?_⟩
  intro value member
  obtain ⟨raw,belongs,equal⟩ := List.mem_map.mp member
  subst value
  have previousMember := (membership raw).mp belongs
  rw [ite_eq_right noAdd] at previousMember
  rw [← encoded]
  exact List.mem_map.mpr ⟨raw,previousMember.2,rfl⟩

theorem deletionVcSubset_realContents {before after : Heap} {vc : Nat} {label : N → Int} {root : N} {nodes : List N}
    (typed : before vc = some (.set (encodeNodes label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : DeletionVcSubset before after vc) :
    ∃ next : List N, after vc = some (.set (encodeNodes label next)) ∧
      (∀ node ∈ next, node ≠ root) ∧ ∀ node ∈ next, label node ∈ nodes.map label := by
  obtain ⟨values,afterTyped,subset⟩ := run _ typed
  have domain : RealNodeValues label root values := fun value member => realNodeValues_encoded real value (subset value member)
  obtain ⟨next,encoded,realNext⟩ := realNodeValues_decoded domain
  refine ⟨next,by simpa only [encoded] using afterTyped,realNext,?_⟩
  intro node member
  have old := subset (.integer (label node)) (by rw [encoded]; exact List.mem_map.mpr ⟨node,member,rfl⟩)
  obtain ⟨previous,belongs,equal⟩ := List.mem_map.mp old
  exact List.mem_map.mpr ⟨previous,belongs,Value.integer.inj equal⟩

end LNF.Reducible.DfsD3
