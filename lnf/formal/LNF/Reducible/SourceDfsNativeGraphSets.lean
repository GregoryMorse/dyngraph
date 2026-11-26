module

public import LNF.Reducible.SourceDfsBackendMethodOuter

@[expose] public section

/-! Native plain-integer set membership and actual add/remove/discard effects.
    Enumeration is not insertion order: a changed set may have any permutation
    of its computed contents. No-op branches leave the actual heap unchanged.
    Logical container semantics only; no hashing/physical/cost refinement. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive NativeGraphSetMethod where
  | add | remove | discard
  deriving DecidableEq

def nativeIntSetContains (heap : Heap) (receiver : Value) (value : Int) : Option Bool :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.set entries) => some (decide (.integer value ∈ entries))
    | _ => none
  | _ => none

inductive SourceNativeGraphSetRun : NativeGraphSetMethod → Heap → Value → Int → Heap → Prop where
  | addPresent {heap : Heap} {address : Nat} {values : List Int} {value : Int}
      (typed : heap address = some (.set (values.map Value.integer)))
      (unique : values.Nodup) (present : value ∈ values) :
      SourceNativeGraphSetRun .add heap (.reference address) value heap
  | addFresh {heap : Heap} {address : Nat} {values next : List Int} {value : Int}
      (typed : heap address = some (.set (values.map Value.integer)))
      (unique : values.Nodup) (absent : value ∉ values) (enumeration : next.Perm (value :: values)) :
      SourceNativeGraphSetRun .add heap (.reference address) value
        (replaceObject heap address (.set (next.map Value.integer)))
  | removePresent {heap : Heap} {address : Nat} {values next : List Int} {value : Int}
      (typed : heap address = some (.set (values.map Value.integer)))
      (unique : values.Nodup) (present : value ∈ values)
      (enumeration : next.Perm (values.filter (fun entry => entry != value))) :
      SourceNativeGraphSetRun .remove heap (.reference address) value
        (replaceObject heap address (.set (next.map Value.integer)))
  | discardAbsent {heap : Heap} {address : Nat} {values : List Int} {value : Int}
      (typed : heap address = some (.set (values.map Value.integer)))
      (unique : values.Nodup) (absent : value ∉ values) :
      SourceNativeGraphSetRun .discard heap (.reference address) value heap
  | discardPresent {heap : Heap} {address : Nat} {values next : List Int} {value : Int}
      (typed : heap address = some (.set (values.map Value.integer)))
      (unique : values.Nodup) (present : value ∈ values)
      (enumeration : next.Perm (values.filter (fun entry => entry != value))) :
      SourceNativeGraphSetRun .discard heap (.reference address) value
        (replaceObject heap address (.set (next.map Value.integer)))

theorem sourceNativeGraphSetRun_primitive {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method heap receiver value after) :
    after = heap ∨ SetMutation heap after := by
  cases run with
  | addPresent => exact Or.inl rfl
  | addFresh typed unique absent enumeration => exact Or.inr (.change typed)
  | removePresent typed unique present enumeration => exact Or.inr (.change typed)
  | discardAbsent => exact Or.inl rfl
  | discardPresent typed unique present enumeration => exact Or.inr (.change typed)

theorem sourceNativeGraphSetRun_membership {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method heap receiver value after) :
    ∃ (address : Nat) (previous current : List Int),
      receiver = .reference address ∧
      heap address = some (.set (previous.map Value.integer)) ∧
      after address = some (.set (current.map Value.integer)) ∧
      previous.Nodup ∧ current.Nodup ∧
      ∀ candidate, (candidate ∈ current ↔
        if method = .add then candidate = value ∨ candidate ∈ previous
        else candidate ≠ value ∧ candidate ∈ previous) := by
  cases run with
  | @addPresent heap address values value typed unique present =>
    refine ⟨address, values, values, rfl, typed, typed, unique, unique, ?_⟩
    intro candidate
    exact ⟨fun member => Or.inr member, fun alternatives => alternatives.elim (fun same => same ▸ present) id⟩
  | @addFresh heap address values next value typed unique absent enumeration =>
    refine ⟨address, values, next, rfl, typed, replaceObject_at _ _ _, unique,
      enumeration.nodup_iff.mpr (List.nodup_cons.mpr ⟨absent, unique⟩), ?_⟩
    intro candidate
    simpa using enumeration.mem_iff
  | @removePresent heap address values next value typed unique present enumeration =>
    refine ⟨address, values, next, rfl, typed, replaceObject_at _ _ _, unique,
      enumeration.nodup_iff.mpr (unique.filter _), ?_⟩
    intro candidate
    simpa [List.mem_filter, and_comm] using enumeration.mem_iff (a := candidate)
  | @discardAbsent heap address values value typed unique absent =>
    refine ⟨address, values, values, rfl, typed, typed, unique, unique, ?_⟩
    intro candidate
    exact ⟨fun member => ⟨fun same => absent (same ▸ member), member⟩, And.right⟩
  | @discardPresent heap address values next value typed unique present enumeration =>
    refine ⟨address, values, next, rfl, typed, replaceObject_at _ _ _, unique,
      enumeration.nodup_iff.mpr (unique.filter _), ?_⟩
    intro candidate
    simpa [List.mem_filter, and_comm] using enumeration.mem_iff (a := candidate)

theorem sourceNativeGraphSetRemove_requiresMember {heap after : Heap} {receiver : Value} {value : Int}
    (run : SourceNativeGraphSetRun .remove heap receiver value after) :
    nativeIntSetContains heap receiver value = some true := by
  cases run with
  | removePresent typed unique present enumeration =>
    simp [nativeIntSetContains, typed, List.mem_map, present]

theorem sourceNativeGraphSetRemove_absent_noNormalRun {heap after : Heap} {receiver : Value} {value : Int}
    (absent : nativeIntSetContains heap receiver value = some false) :
    ¬ SourceNativeGraphSetRun .remove heap receiver value after := by
  intro run
  have present := sourceNativeGraphSetRemove_requiresMember run
  rw [absent] at present
  cases present

theorem sourceNativeGraphSetRun_history {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {receiver : Value} {method : NativeGraphSetMethod} {value : Int}
    (run : SourceNativeGraphSetRun method before.heap receiver value after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]
    exact .done _
  · exact .set mutation (.done _)

end LNF.Reducible.DfsD3
