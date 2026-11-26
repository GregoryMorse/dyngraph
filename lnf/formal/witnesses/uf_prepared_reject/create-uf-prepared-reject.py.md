import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
(f/'SourceUfRebuildCallerFrames.lean').write_text('''import LNF.Reducible.SourceUfRebuildWholeHelper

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
''')
# Use the existing exact caller statement, replacing only premises now derived.
src=(f/'SourceUfRejectBoundObservations.lean').read_text();a=src.index('theorem ');b=src.index(' := by',a)
sig=src[a:b]
sig=sig.replace('sourceUfReject_dryEscape_boundObservations','sourceUfPreparedRejectRun_restoreObservations').replace('{before captured','{before swept rebuilt captured')
sig=sig.replace('{data : UfInsertionPayload}','{initialDfs : DfsSnapshotPayload}')
sig=sig.replace('    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}\n','')
a=sig.index('    (storage :');b=sig.index('    {succCell',a)
sig=sig[:a]+'''    {tuple counter : Nat}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
'''+sig[b:]
sig=sig.replace('x y before\n      captured registered','x y rebuilt\n      captured registered')
a=sig.index('    (lpOwned :');b=sig.index('    (notFrame :',a);sig=sig[:a]+sig[b:]
a=sig.index(' :\n    (UfRollbackSnapshotObservations');sig=sig[:a]+sig[a:].replace(' :\n    (UfRollbackSnapshotObservations before.heap',' :\n    ∃ data : UfInsertionPayload, data.dfs = initialDfs ∧ UfInsertionPayloadReads rebuilt.heap targets data ∧\n    (UfRollbackSnapshotObservations rebuilt.heap',1)
base=(f/'SourceUfRebuildWholeHelper.lean').read_text();a=base.index('  have caller :=');b=base.index('  have observed :=',a);derive=base[a:b]
derive='''  have capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured := by
    cases preamble with
    | preamble capture successor predecessor registration => exact capture
'''+derive
proof='''  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := storage.predecessors.typed
  have succFrame := sourceUfRebuild_sweepCounterGraphFrame storage.core.live succTyped (by intros; intro h; cases h) sweep suffix
  have predFrame := sourceUfRebuild_sweepCounterGraphFrame storage.core.live predTyped (by intros; intro h; cases h) sweep suffix
  have succRowFrame := sourceUfRebuild_sweepCounterGraphFrame storage.core.live succRow (by intros; intro h; cases h) sweep suffix
  have predRowFrame := sourceUfRebuild_sweepCounterGraphFrame storage.core.live predRow (by intros; intro h; cases h) sweep suffix
  have currentX : readSubscript rebuilt.heap (.reference successors) (.integer x) = some (.reference succCell) := by
    simpa only [readSubscript,succFrame] using xRead
  have currentY : readSubscript rebuilt.heap (.reference successors) (.integer y) = some yReceiver := by
    simpa only [readSubscript,succFrame] using yRead
  have currentPred : readSubscript rebuilt.heap (.reference predecessors) (.integer y) = some (.reference predCell) := by
    simpa only [readSubscript,predFrame] using predRead
  obtain ⟨selfAttrs,selfOrder,selfTyped⟩ := ufReadAttribute_beforeType originalCounter
  have currentCounter := (sourceUfRebuild_sweepCounterNamedFieldFrame storage.core.live selfTyped
    (by decide : "rejected_ops" ≠ "lp") (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sweep suffix).trans originalCounter
  have currentSucc := (sourceUfRebuild_sweepCounterNamedFieldFrame storage.core.live selfTyped
    (by decide : "succ" ≠ "lp") (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sweep suffix).trans succField
  have currentPredField := (sourceUfRebuild_sweepCounterNamedFieldFrame storage.core.live selfTyped
    (by decide : "pred" ≠ "lp") (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sweep suffix).trans predField
  refine ⟨data,same,reads,?_⟩
  exact sourceUfReject_dryEscape_boundObservations ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors
    owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different
    owners.2.2.2.2 reads dataItems currentX currentY currentPred (succRowFrame.trans succRow) (predRowFrame.trans predRow)
    preamble edge dfs owners.2.2.2.1 forestComplete notFrame currentCounter currentSucc currentPredField rejection
'''
(f/'SourceUfPreparedReject.lean').write_text('''import LNF.Reducible.SourceUfRebuildCallerFrames
import LNF.Reducible.SourceUfRejectBoundObservations

/-! Concrete prepared dry-ESCAPE rejection, with guard/counter/graph reads
    transported from ordinary pre-sweep storage and all UF inputs produced
    by actual rebuild. Full caller normal branch, not fallback exceptions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+' := by\n'+derive+proof+'\nend LNF.Reducible.DfsD3\n')
