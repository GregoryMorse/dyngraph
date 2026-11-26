import LNF.Reducible.SourceUfRejectPairedRollback

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

/-- Protect both dictionaries and every original referenced row through the
    ACTUAL insertion DFS, including non-endpoint graph rows. -/
theorem sourceUfHeaderReject_graphRows
    {inserted probed : OwnedHeap} {tree children intervals reverse succ pred : Nat} {x y : Int}
    (storage : CallerGraphStorage inserted tree children intervals reverse succ pred)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed) :
    GraphCellRegistry probed succ ∧ GraphCellRegistry probed pred ∧
    probed.heap succ = inserted.heap succ ∧ probed.heap pred = inserted.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript inserted.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript probed.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      probed.heap cell = inserted.heap cell ∧ probed.owners cell = inserted.owners cell := by
  have dfsResult := sourceCallerInsertionDfsRun_result storage dfs
  have graphFrame := dfsResult.2.2.1
  have succDfs := graphFrame _ _ storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have predDfs := graphFrame _ _ storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have succFrame := succDfs.1
  have predFrame := predDfs.1
  refine ⟨dfsResult.1.successors,dfsResult.1.predecessors,succFrame,predFrame,?_⟩
  intro dictionary selected key cell read
  have registry : GraphCellRegistry inserted dictionary := by
    rcases selected with rfl | rfl
    · exact storage.successors
    · exact storage.predecessors
  have dictFrame : probed.heap dictionary = inserted.heap dictionary := by
    rcases selected with rfl | rfl
    · exact succFrame
    · exact predFrame
  obtain ⟨actual,values,reference,owned,typed⟩ := registry.cells key (.reference cell) read
  have same : cell = actual := by injection reference
  subst actual
  have first := graphFrame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])
  exact ⟨by simpa only [readSubscript,dictFrame] using read,
    first.1,first.2⟩


end LNF.Reducible.DfsD3
