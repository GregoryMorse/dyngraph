module

public import LNF.Reducible.SourceUfRebuildWholeHelper

public section

/-! Existing graph objects and unassigned caller fields survive the actual
    normal sweep/counter suffix. These frames derive caller-entry reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_nonAttribute {before after : OwnedHeap} {self address : Nat}
    {name : String} {value : Value} {object : Object}
    (typed : before.heap address = some object)
    (nonAttribute : ∀ attrs order, object ≠ .attributes attrs order)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i targetObject
  cases targetObject <;> simp at actual
  have different : address ≠ self := by
    intro same
    rw [same,targetTyped] at typed
    exact nonAttribute _ _ (Option.some.inj typed).symm
  exact ufAttributeAssign_other different run

private theorem sweep_objectFrame {before after : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple address : Nat} {object : Object}
    (live : StorageLive before) (typed : before.heap address = some object)
    (nonAttribute : ∀ attrs order, object ≠ .attributes attrs order)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    after.heap address = before.heap address := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have memory := (sourceUfSweep_returnMemory live sweep).1
    have first := memory.objects _ _ typed
    have second := assign_nonAttribute (first.trans typed) nonAttribute lpWrite
    have third := assign_nonAttribute (second.trans (first.trans typed)) nonAttribute parentWrite
    exact (assign_nonAttribute (third.trans (second.trans (first.trans typed))) nonAttribute typeWrite).trans
      (third.trans (second.trans first))

private theorem suffix_objectFrame {before after : OwnedHeap} {self counter counts address : Nat} {object : Object}
    (typed : before.heap address = some object)
    (nonAttribute : ∀ attrs order, object ≠ .attributes attrs order)
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    after.heap address = before.heap address := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have first := allocateOwned_existingObjects counterCall _ _ typed
    have second := allocateOwned_existingObjects listCall _ _ (first.trans typed)
    have third := assign_nonAttribute (second.trans (first.trans typed)) nonAttribute countsWrite
    have fourth := assign_nonAttribute (third.trans (second.trans (first.trans typed))) nonAttribute workWrite
    have fifth := assign_nonAttribute (fourth.trans (third.trans (second.trans (first.trans typed)))) nonAttribute sizeWrite
    exact (assign_nonAttribute (fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed))))) nonAttribute rebuildsWrite).trans
      (fifth.trans (fourth.trans (third.trans (second.trans first))))

theorem sourceUfRebuild_sweepCounterGraphFrame {before swept rebuilt : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple counter counts address : Nat} {object : Object}
    (live : StorageLive before) (typed : before.heap address = some object)
    (nonAttribute : ∀ attrs order, object ≠ .attributes attrs order)
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept rebuilt) :
    rebuilt.heap address = before.heap address := by
  have first := sweep_objectFrame live typed nonAttribute sweep
  exact (suffix_objectFrame (first.trans typed) nonAttribute suffix).trans first

theorem sourceUfRebuild_sweepCounterNamedFieldFrame {before swept rebuilt : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple counter counts : Nat}
    {attrs : String → Option Value} {attrOrder : List String} {name : String}
    (live : StorageLive before) (typed : before.heap self = some (.attributes attrs attrOrder))
    (nonLp : name ≠ "lp") (nonParents : name ≠ "loopParent") (nonTypes : name ≠ "looptype")
    (nonCounts : name ≠ "loopcounts") (nonWork : name ≠ "work")
    (nonSize : name ≠ "last_size") (nonRebuilds : name ≠ "rebuilds")
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept rebuilt) :
    readAttribute rebuilt.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  have first : readAttribute swept.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
    cases sweep with
    | rebuild evaluated run unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
      have memory := (sourceUfSweep_returnMemory live run).1
      exact (ufAttributeAssign_namedFieldFrame nonTypes typeWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonParents parentWrite).trans
          ((ufAttributeAssign_namedFieldFrame nonLp lpWrite).trans
            (existingObjects_attribute memory.objects typed name)))
  have sweptLive : StorageLive swept := by
    cases sweep with
    | rebuild evaluated run unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
      have memory := (sourceUfSweep_returnMemory live run).1
      exact ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live
        (ownedTreeAttributeAssign_live memory.live lpWrite) parentWrite) typeWrite
  exact (sourceUfRebuild_counterSuffixFieldFrame sweptLive nonCounts nonWork nonSize nonRebuilds suffix).trans first

end LNF.Reducible.DfsD3
