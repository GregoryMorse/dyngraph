module

public import LNF.Reducible.SourceUfRebuildCallerFrames
import LNF.Reducible.SourceUfRejectBoundObservations

public section

/-! Concrete prepared dry-ESCAPE rejection, with guard/counter/graph reads
    transported from ordinary pre-sweep storage and all UF inputs produced
    by actual rebuild. Full caller normal branch, not fallback exceptions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfPreparedRejectRun_restoreObservations {before swept rebuilt captured registered inserted probed final : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
    {tuple counter : Nat}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y rebuilt
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    (notFrame : token ≠ 0)
    {count : Int}
    (originalCounter : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    ∃ data : UfInsertionPayload, data.dfs = initialDfs ∧ UfInsertionPayloadReads rebuilt.heap targets data ∧
    (UfRollbackSnapshotObservations rebuilt.heap final.heap self successors predecessors targets data ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1))) ∧
    (readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
    readAttribute inserted.heap (.reference self) "succ" = some (.reference successors)) ∧
    ((∃ middle successor predecessor,
      readAttribute registered.heap (.reference self) "succ" = some (.reference successors) ∧
      readSubscript registered.heap (.reference successors) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add registered.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference predecessors) ∧
      readSubscript middle (.reference predecessors) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x inserted.heap) ∧
    ∃ (dryAfter cleaned restored cleanupMiddle : OwnedHeap) (body : Nat)
      (childRows intervalRows : List UfSavedRow),
      SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .escape body ∧
      readAttribute dryAfter.heap (.reference self) "succ" = some (.reference successors) ∧
      SourceUfRejectDiscardRun successors x y hadSucc dryAfter cleanupMiddle ∧
      readAttribute cleanupMiddle.heap (.reference self) "pred" = some (.reference predecessors) ∧
      SourceUfRejectDiscardRun predecessors y x hadPred cleanupMiddle cleaned ∧
      SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored ∧
      SourceUfRejectReturnRun self error restored final completion ∧
      readAttribute final.heap (.reference self) "succ" = some (.reference successors) ∧
      readAttribute final.heap (.reference self) "pred" = some (.reference predecessors)) := by
  have capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured := by
    cases preamble with
    | preamble capture successor predecessor registration => exact capture
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder := by
    simpa only [equality.1,equality.2] using complete
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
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

end LNF.Reducible.DfsD3
