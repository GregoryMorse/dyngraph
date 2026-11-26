module

public import LNF.Reducible.SourceDfsRestoreOuter

public section

/-! Literal init_dfs return RHS: Tree(0) then [1,2], {0:that list},
    {1:0,2:0}. These are THREE actual fresh allocations, not an empty clock
    followed by fabricated stores. All roles/data are constructed outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def initIntervalEntries (cell : Nat) : Int → Option Value :=
  fun key => if key = 0 then some (.reference cell) else none

@[expose] def initReverseEntries : Int → Option Value :=
  fun key => if key = 1 then some (.integer 0) else if key = 2 then some (.integer 0) else none

inductive SourceInitClockRun (cell intervals reverse : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | create {listed intervalled after : OwnedHeap}
      (list : allocateOwned before cell (.intervalList 0) (.array [.integer 1, .integer 2]) = some listed)
      (interval : allocateOwned listed intervals .intervalDictionary (.dictionary (initIntervalEntries cell) [0]) = some intervalled)
      (rev : allocateOwned intervalled reverse .reverseDictionary (.dictionary initReverseEntries [1,2]) = some after) :
      SourceInitClockRun cell intervals reverse before after

theorem sourceInitClock_live {before after : OwnedHeap} {cell intervals reverse : Nat}
    (live : StorageLive before) (run : SourceInitClockRun cell intervals reverse before after) : StorageLive after := by
  cases run with
  | create list interval rev => exact allocateOwned_live (allocateOwned_live (allocateOwned_live live list) interval) rev

theorem sourceInitClock_existingFrame {before after : OwnedHeap} {cell intervals reverse : Nat}
    (run : SourceInitClockRun cell intervals reverse before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | create list interval rev =>
    intro address object typed
    have first := allocateOwned_existingObjects list address object typed
    have second := allocateOwned_existingObjects interval address object (first.trans typed)
    have third := allocateOwned_existingObjects rev address object (second.trans (first.trans typed))
    exact third.trans (second.trans first)

theorem sourceInitClock_payloads {before after : OwnedHeap} {cell intervals reverse : Nat}
    (run : SourceInitClockRun cell intervals reverse before after) :
    after.heap cell = some (.array [.integer 1, .integer 2]) ∧
    after.heap intervals = some (.dictionary (initIntervalEntries cell) [0]) ∧
    after.heap reverse = some (.dictionary initReverseEntries [1,2]) := by
  cases run with
  | create list interval rev =>
    have array := (allocateOwned_new_role list).2
    have first := allocateOwned_existingObjects interval cell _ array
    have second := allocateOwned_existingObjects rev cell _ (first.trans array)
    have dict := (allocateOwned_new_role interval).2
    exact ⟨second.trans (first.trans array), (allocateOwned_existingObjects rev intervals _ dict).trans dict,
      (allocateOwned_new_role rev).2⟩

theorem sourceInitClock_storage {before after : OwnedHeap} {cell intervals reverse : Nat}
    (live : StorageLive before) (run : SourceInitClockRun cell intervals reverse before after) :
    Nonempty (TimestampStorage after.owners after.heap (.reference intervals) (.reference reverse)) := by
  cases run with
  | create list interval rev =>
    have listedLive := allocateOwned_live live list
    have intervalLive := allocateOwned_live listedLive interval
    have arrayOwned := (allocateOwned_new_role list).1
    have arrayNext := (allocateOwned_old_frame listedLive arrayOwned interval).2.trans arrayOwned
    have arrayLast := (allocateOwned_old_frame intervalLive arrayNext rev).2.trans arrayNext
    have intervalOwned := (allocateOwned_new_role interval).1
    have intervalRead := (allocateOwned_new_role interval).2
    have frame := allocateOwned_old_frame intervalLive intervalOwned rev
    refine ⟨{
      intervalAddress := intervals
      intervalReference := rfl
      intervalOwned := frame.2.trans intervalOwned
      intervalEntries := initIntervalEntries cell
      intervalOrder := [0]
      intervalHeap := frame.1.trans intervalRead
      reverseAddress := reverse
      reverseReference := rfl
      reverseOwned := (allocateOwned_new_role rev).1
      cellsOwned := ?_ }⟩
    intro node value read
    have typed := frame.1.trans intervalRead
    have lookup : initIntervalEntries cell node = some value := by simpa only [readSubscript, typed] using read
    by_cases same : node = 0
    · have equal : .reference cell = value := by simpa [initIntervalEntries, same] using lookup
      exact ⟨cell, equal.symm, by simpa [same] using arrayLast⟩
    · simp [initIntervalEntries, same] at lookup

inductive SourceInitDfsRun (layout : TreeConstructorLayout) (cell intervals reverse : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {constructed after : OwnedHeap}
      (tree : SourceTreeConstructorRun layout 0 false false before constructed)
      (clock : SourceInitClockRun cell intervals reverse constructed after) :
      SourceInitDfsRun layout cell intervals reverse before after

theorem sourceInitDfs_attributes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) order) := by
  cases run with
  | initializeRun tree clock =>
    obtain ⟨order, typed⟩ := sourceTreeConstructor_attributes tree
    exact ⟨order, (sourceInitClock_existingFrame clock _ _ typed).trans typed⟩

end LNF.Reducible.DfsD3
