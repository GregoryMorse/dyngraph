module

public import LNF.Reducible.SourceUfRejectGraphFrames

public section

/-! Actual dry-call allocation and paired conditional graph rollback. Aliased
    endpoint rows are allowed; original memberships determine both flags. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem allocation_frame {before after : OwnedHeap} {address allocated : Nat}
    {old object : Object} {role : StorageRole}
    (typed : before.heap address = some old)
    (run : allocateOwned before allocated role object = some after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have different : address ≠ allocated := by
    intro same
    rw [same,allocateOwned_fresh run] at typed
    cases typed
  exact ⟨allocateOwned_existingObjects run _ _ typed,
    by simp [(allocateOwned_result run).2,different]⟩

theorem sourceUfDryCall_setFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body address : Nat} {result : UfDryRunOutcome} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : SourceUfDryCallRun layout x y before after result body) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | call dispatch argument callee =>
    have first := allocation_frame typed argument
    have second := sourceUfDryRunExtend_setFrame (first.1.trans typed) callee
    exact ⟨second.1.trans first.1,second.2.trans first.2⟩

theorem sourceUfDryCall_dictionaryFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body address : Nat} {result : UfDryRunOutcome}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfDryCallRun layout x y before after result body) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | call dispatch argument callee =>
    have first := allocation_frame typed argument
    have second := sourceUfDryRunExtend_dictionaryFrame (first.1.trans typed) callee
    exact ⟨second.1.trans first.1,second.2.trans first.2⟩

private theorem dry_registry {before after : OwnedHeap} {graph : Nat} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome}
    (registry : GraphCellRegistry before graph)
    (run : SourceUfDryCallRun layout x y before after result body) :
    GraphCellRegistry after graph ∧ after.heap graph = before.heap graph := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dict := sourceUfDryCall_dictionaryFrame typed run
  refine ⟨⟨dict.2.trans registry.owned,⟨entries,order,dict.1.trans typed⟩,?_⟩,dict.1⟩
  intro key value read
  have old : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,dict.1] using read
  obtain ⟨cell,values,reference,owned,setTyped⟩ := registry.cells key value old
  have row := sourceUfDryCall_setFrame setTyped run
  exact ⟨cell,values,reference,row.2.trans owned,row.1.trans setTyped⟩

/-- Protect both dictionaries and every original referenced row through the
    ACTUAL insertion DFS and dry call, including non-endpoint graph rows. -/
theorem sourceUfReject_graphRows_afterDryCall
    {inserted probed after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {x y : Int}
    {layout : UfDryRunLayout} {body : Nat} {result : UfDryRunOutcome}
    (storage : CallerGraphStorage inserted tree children intervals reverse succ pred)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed)
    (dry : SourceUfDryCallRun layout x y probed after result body) :
    GraphCellRegistry after succ ∧ GraphCellRegistry after pred ∧
    after.heap succ = inserted.heap succ ∧ after.heap pred = inserted.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript inserted.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript after.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      after.heap cell = inserted.heap cell ∧ after.owners cell = inserted.owners cell := by
  have dfsResult := sourceCallerInsertionDfsRun_result storage dfs
  have graphFrame := dfsResult.2.2.1
  have succDry := dry_registry dfsResult.1.successors dry
  have predDry := dry_registry dfsResult.1.predecessors dry
  have succDfs := graphFrame _ _ storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have predDfs := graphFrame _ _ storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have succFrame := succDry.2.trans succDfs.1
  have predFrame := predDry.2.trans predDfs.1
  refine ⟨succDry.1,predDry.1,succFrame,predFrame,?_⟩
  intro dictionary selected key cell read
  have registry : GraphCellRegistry inserted dictionary := by
    rcases selected with rfl | rfl
    · exact storage.successors
    · exact storage.predecessors
  have dictFrame : after.heap dictionary = inserted.heap dictionary := by
    rcases selected with rfl | rfl
    · exact succFrame
    · exact predFrame
  obtain ⟨actual,values,reference,owned,typed⟩ := registry.cells key (.reference cell) read
  have same : cell = actual := by injection reference
  subst actual
  have first := graphFrame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])
  have second := sourceUfDryCall_setFrame (first.1.trans typed) dry
  exact ⟨by simpa only [readSubscript,dictFrame] using read,
    second.1.trans first.1,second.2.trans first.2⟩


private def conditionalDiscard (had : Bool) (receiver : Nat) (value : Int)
    (previous : Nat → Int → Prop) : Nat → Int → Prop :=
  if had then previous else nativeGraphSetUpdate .discard receiver value previous

private theorem conditional_cancel {previous : Nat → Int → Prop}
    {successor predecessor : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (succFlag : hadSucc = true ↔ previous successor y)
    (predFlag : hadPred = true ↔ previous predecessor x) :
    conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y
        (nativeGraphSetUpdate .add predecessor x
          (nativeGraphSetUpdate .add successor y previous))) = previous := by
  funext address candidate
  apply propext
  cases hadSucc <;> cases hadPred <;>
    by_cases first : address = successor <;> by_cases second : address = predecessor <;>
    by_cases source : candidate = x <;> by_cases target : candidate = y <;>
    simp_all [conditionalDiscard,nativeGraphSetUpdate]

private theorem discard_membership {before after : OwnedHeap} {dictionary cell : Nat}
    {key value : Int} {had : Bool}
    (read : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell))
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    nativeSetMembers after.heap = conditionalDiscard had cell value (nativeSetMembers before.heap) := by
  cases run with
  | skip => rfl
  | discard actual call =>
    have same := Option.some.inj (actual.symm.trans read)
    rw [same] at call
    exact sourceNativeGraphSetRun_allMembership call

private theorem discard_dictionary {before after : OwnedHeap} {dictionary address : Nat}
    {key value : Int} {had : Bool} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    after.heap address = before.heap address := by
  cases run with
  | skip => rfl
  | discard read call => exact sourceNativeGraphSetRun_dictionaryFrame typed call

private theorem cleanup_membership {before after : OwnedHeap} {succ pred successor predecessor : Nat}
    {x y : Int} {hadSucc hadPred : Bool}
    (registry : GraphCellRegistry before pred)
    (succRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    nativeSetMembers after.heap = conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y (nativeSetMembers before.heap)) := by
  cases run with
  | @cleanup middle _ first second =>
    obtain ⟨entries,order,typed⟩ := registry.typed
    have frame := discard_dictionary typed first
    have current : readSubscript middle.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
      simpa only [readSubscript,frame] using predRead
    rw [discard_membership current second,discard_membership succRead first]

/-- Actual paired add, insertion DFS, complete dry call and recorded-flag
    cleanup recover every original graph row's integer memberships. Endpoint
    rows may alias and x may equal y; no unchanged intermediate state is assumed. -/
theorem sourceUfReject_pairedGraphRollback
    {before inserted probed dryAfter final : OwnedHeap}
    {tree children intervals reverse succ pred successor predecessor : Nat} {x y : Int}
    {layout : UfDryRunLayout} {body : Nat} {result : UfDryRunOutcome} {hadSucc hadPred : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (succRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (succFlag : hadSucc = true ↔ nativeSetMembers before.heap successor y)
    (predFlag : hadPred = true ↔ nativeSetMembers before.heap predecessor x)
    (insert : SourceCallerEdgeRun .add succ pred x y before inserted)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed)
    (dry : SourceUfDryCallRun layout x y probed dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred dryAfter final) :
    final.heap succ = before.heap succ ∧ final.heap pred = before.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers before.heap cell := by
  have insertedStorage := sourceCallerEdgeRun_storage storage insert
  have graph := sourceUfReject_graphRows_afterDryCall insertedStorage dfs dry
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := storage.predecessors.typed
  have insertSucc := sourceCallerEdgeRun_dictionaryFrame succTyped insert
  have insertPred := sourceCallerEdgeRun_dictionaryFrame predTyped insert
  have succFrame := graph.2.2.1.trans insertSucc
  have predFrame := graph.2.2.2.1.trans insertPred
  have currentSucc : readSubscript dryAfter.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript,succFrame] using succRead
  have currentPred : readSubscript dryAfter.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
    simpa only [readSubscript,predFrame] using predRead
  have cleanupFrame := sourceUfRejectGraphCleanup_frames cleanup
  have finalSucc := cleanupFrame.2 _ _ (succFrame.trans succTyped) (by trivial)
  have finalPred := cleanupFrame.2 _ _ (predFrame.trans predTyped) (by trivial)
  have fullSucc := finalSucc.trans succFrame
  have fullPred := finalPred.trans predFrame
  have cleaned := cleanup_membership graph.2.1 currentSucc currentPred cleanup
  have added := sourceCallerEdgeRun_membership storage succRead predRead insert
  have cancelled := conditional_cancel succFlag predFlag
  refine ⟨fullSucc,fullPred,?_⟩
  intro dictionary selected key cell read
  have insertDict : inserted.heap dictionary = before.heap dictionary := by
    rcases selected with rfl | rfl
    · exact insertSucc
    · exact insertPred
  have insertedRead : readSubscript inserted.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
    simpa only [readSubscript,insertDict] using read
  have rowFrame := (graph.2.2.2.2 dictionary selected key cell insertedRead).2.1
  have members : nativeSetMembers dryAfter.heap cell = nativeSetMembers inserted.heap cell := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,rowFrame]
  have finalDict : final.heap dictionary = before.heap dictionary := by
    rcases selected with rfl | rfl
    · exact fullSucc
    · exact fullPred
  refine ⟨by simpa only [readSubscript,finalDict] using read,?_⟩
  have atCell : conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y (nativeSetMembers dryAfter.heap)) cell =
      conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y (nativeSetMembers inserted.heap)) cell := by
    funext candidate
    cases hadSucc <;> cases hadPred <;> simp [conditionalDiscard,nativeGraphSetUpdate,members]
  have recovered : conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y (nativeSetMembers inserted.heap)) cell =
      nativeSetMembers before.heap cell := by
    rw [added]
    exact congrArg (fun values => values cell) cancelled
  exact (congrArg (fun values => values cell) cleaned).trans (atCell.trans recovered)

end LNF.Reducible.DfsD3
