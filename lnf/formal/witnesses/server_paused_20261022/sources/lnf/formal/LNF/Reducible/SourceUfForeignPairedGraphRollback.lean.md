import LNF.Reducible.SourceUfForeignGraphRows

/-! General paired graph rollback through actual failing fallback. Original
membership flags are explicit; aliased endpoint cells and self edges are allowed.
Caller registration/preamble flag derivation and restore suffix remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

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

theorem sourceUfForeignFallbackReject_pairedGraphRollback
    {before inserted probed dryAfter entered failed final : OwnedHeap}
    {tree children intervals reverse succ pred successor predecessor : Nat} {x y : Int}
    {layout : TreeConstructorLayout}
    {self sources allsources stack visited freshIntervals freshReverse parents types lp forest token : Nat}
    {mode : Option Nat} {count : Int} {hadSucc hadPred : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (succRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (succFlag : hadSucc = true ↔ nativeSetMembers before.heap successor y)
    (predFlag : hadPred = true ↔ nativeSetMembers before.heap predecessor x)
    (insert : SourceCallerEdgeRun .add succ pred x y before inserted)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed)
    (callerOwned : before.owners self = some (.privateStorage token))
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,tree,intervals⟩ x y probed dryAfter .foreign body)
    (increment : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self succ pred sources allsources stack visited freshIntervals freshReverse parents types lp forest mode entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred failed final) :
    final.heap succ = before.heap succ ∧ final.heap pred = before.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers before.heap cell := by
  have insertedStorage := sourceCallerEdgeRun_storage storage insert
  have insertedOwned : inserted.owners self = some (.privateStorage token) := by
    simpa only [sourceCallerEdgeRun_owners insert] using callerOwned
  have graph := sourceUfForeignFallbackReject_graphRows insertedStorage dfs insertedOwned dry increment fallback
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := storage.predecessors.typed
  have insertSucc := sourceCallerEdgeRun_dictionaryFrame succTyped insert
  have insertPred := sourceCallerEdgeRun_dictionaryFrame predTyped insert
  have succFrame := graph.2.2.1.trans insertSucc
  have predFrame := graph.2.2.2.1.trans insertPred
  have currentSucc : readSubscript failed.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript,succFrame] using succRead
  have currentPred : readSubscript failed.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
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
  have members : nativeSetMembers failed.heap cell = nativeSetMembers inserted.heap cell := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,rowFrame]
  have finalDict : final.heap dictionary = before.heap dictionary := by
    rcases selected with rfl | rfl
    · exact fullSucc
    · exact fullPred
  refine ⟨by simpa only [readSubscript,finalDict] using read,?_⟩
  have atCell : conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y (nativeSetMembers failed.heap)) cell =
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
