module

public import LNF.Reducible.SourceUfRejectHelperGraphFrame
import LNF.Reducible.SourceUfRejectGuardBinding

public section

/-! Fixed-vertex reject(): the literal preamble (capture, native had_succ/had_pred guards,
empty registration) binds the recorded flags and trial-edge receivers from the BEFORE graph,
so the complete trial-add / DFS / dry call / cleanup / restore-helper history returns both
graph dictionaries and every referenced row's integer membership to the BEFORE state. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem member_iff {heap : Heap} {cell : Nat} {values : List Int} {value : Int}
    (row : heap cell = some (.set (values.map Value.integer))) :
    nativeSetMembers heap cell value ↔ value ∈ values := by
  simp [nativeSetMembers,nativeIntSetContains,row,List.mem_map]

theorem sourceUfReject_preamble_graphFrame {before captured registered inserted probed dryAfter cleaned final : OwnedHeap}
    {self successors predecessors token succCell predCell : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    {succValues predValues : List Int} {yReceiver : Value} {hadSucc hadPred : Bool}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (targetRoles : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
        targets.parents, targets.types] → ∃ role, before.owners target = some role ∧ role ≠ .privateStorage 5)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    final.heap successors = before.heap successors ∧ final.heap predecessors = before.heap predecessors ∧
    ∀ dictionary, (dictionary = successors ∨ dictionary = predecessors) → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers before.heap cell := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  have guard := sourceUfReject_fixedVertex_guardBinding succTyped predTyped xRead yRead predRead succRow predRow preamble
  obtain ⟨-,identity,succGuard,predGuard⟩ := guard
  cases preamble with
  | preamble capture successorGuard predecessorGuard registration =>
    have frame := sourceUfInsertionCapture_existingFrame capture
    have succFrame := frame _ _ succTyped
    have predFrame := frame _ _ predTyped
    have registeredHeap : registered.heap = captured.heap := by rw [identity]
    have currentX : readSubscript registered.heap (.reference successors) (.integer x) = some (.reference succCell) := by
      simpa only [registeredHeap,readSubscript,succFrame] using xRead
    have currentY : readSubscript registered.heap (.reference predecessors) (.integer y) = some (.reference predCell) := by
      simpa only [registeredHeap,readSubscript,predFrame] using predRead
    have succRowCaptured : registered.heap succCell = some (.set (succValues.map Value.integer)) := by
      rw [registeredHeap]; exact (frame _ _ succRow).trans succRow
    have predRowCaptured : registered.heap predCell = some (.set (predValues.map Value.integer)) := by
      rw [registeredHeap]; exact (frame _ _ predRow).trans predRow
    have succFlag : hadSucc = true ↔ nativeSetMembers registered.heap succCell y := by
      rw [member_iff succRowCaptured, succGuard]; simp
    have predFlag : hadPred = true ↔ nativeSetMembers registered.heap predCell x := by
      rw [member_iff predRowCaptured, predGuard]; simp
    have helper := sourceUfReject_restoreHelper_graphFrame_registered storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
      forestOwned targetRoles reads items capture registration currentX currentY succFlag predFlag edge dfs dry cleanup run
    refine ⟨helper.1.trans (by rw [registeredHeap]; exact succFrame),
      helper.2.1.trans (by rw [registeredHeap]; exact predFrame),?_⟩
    intro dictionary selected key cell read
    have dictFrame : captured.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact succFrame
      · exact predFrame
    have registry : GraphCellRegistry before dictionary := by
      rcases selected with rfl | rfl
      · exact storage.graph
      · exact predRegistry
    obtain ⟨actual,values,reference,owned,setTyped⟩ := registry.cells key (.reference cell) read
    have same : cell = actual := by injection reference
    subst actual
    have registeredRead : readSubscript registered.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      simpa only [registeredHeap,readSubscript,dictFrame] using read
    obtain ⟨finalRead,finalMembers⟩ := helper.2.2 dictionary selected key cell registeredRead
    refine ⟨finalRead,finalMembers.trans ?_⟩
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,registeredHeap,frame _ _ setTyped]

end LNF.Reducible.DfsD3
