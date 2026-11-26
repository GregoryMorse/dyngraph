module

public import LNF.Reducible.SourceDfsNativeGraphSets

public section

/-! Exact graph receiver reads, native successor membership methods, fresh
    empty set stores and actual dictionary key deletion. Guarded creation has
    both directions. Whole caller/rollback and rebuild are still separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceGraphKeyContains (heap : Heap) (graph : Nat) (key : Int) : Option Bool :=
  match heap graph with
  | some (.dictionary entries _) => some ((entries key).isSome)
  | _ => none

inductive SourceGraphMutationRun (graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | successor {before : OwnedHeap} {after : Heap} {key value : Int} {receiver : Value}
      {method : NativeGraphSetMethod}
      (lookup : readSubscript before.heap (.reference graph) (.integer key) = some receiver)
      (call : SourceNativeGraphSetRun method before.heap receiver value after) :
      SourceGraphMutationRun graph before ⟨after, before.owners⟩
  | freshEmpty {before after : OwnedHeap} {key : Int} {cell : Nat}
      (store : SourceGraphCellStoreRun graph key cell [] before after) :
      SourceGraphMutationRun graph before after
  | deleteKey {before : OwnedHeap} {after : Heap} {key : Int}
      (call : dictionaryDelete before.heap (.reference graph) key = some after) :
      SourceGraphMutationRun graph before ⟨after, before.owners⟩

theorem sourceGraphMutation_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (run : SourceGraphMutationRun graph before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | successor lookup call => exact sourceNativeGraphSetRun_history call
  | freshEmpty store => exact .graphStore store (.done _)
  | deleteKey call => exact .graphDelete call (.done _)

theorem sourceGraphMutation_maintained {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceGraphMutationRun graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceGraphMutation_history run)

inductive SourceEnsureGraphNodeRun (graph : Nat) (key : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | present (guard : sourceGraphKeyContains before.heap graph key = some true) :
      SourceEnsureGraphNodeRun graph key before before
  | absent {after : OwnedHeap} {cell : Nat}
      (guard : sourceGraphKeyContains before.heap graph key = some false)
      (store : SourceGraphCellStoreRun graph key cell [] before after) :
      SourceEnsureGraphNodeRun graph key before after

theorem sourceEnsureGraphNode_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {key : Int}
    (run : SourceEnsureGraphNodeRun graph key before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | present => exact .done _
  | absent guard store => exact .graphStore store (.done _)

inductive SourceGraphBackendHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceGraphBackendHistory tree children intervals reverse graph state state
  | graphMutation {before middle after : OwnedHeap}
      (head : SourceGraphMutationRun graph before middle)
      (tail : SourceGraphBackendHistory tree children intervals reverse graph middle after) :
      SourceGraphBackendHistory tree children intervals reverse graph before after
  | ensureNode {before middle after : OwnedHeap} {key : Int}
      (head : SourceEnsureGraphNodeRun graph key before middle)
      (tail : SourceGraphBackendHistory tree children intervals reverse graph middle after) :
      SourceGraphBackendHistory tree children intervals reverse graph before after
  | backendMethods {before middle after : OwnedHeap}
      (head : SourceBackendMethodHistory tree children intervals reverse graph before middle)
      (tail : SourceGraphBackendHistory tree children intervals reverse graph middle after) :
      SourceGraphBackendHistory tree children intervals reverse graph before after

theorem sourceGraphBackendHistory_transactions {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceGraphBackendHistory tree children intervals reverse graph before after) :
    SourceBackendTransactionHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | graphMutation head tail ih =>
    have history := sourceGraphMutation_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | ensureNode head tail ih =>
    have history := sourceEnsureGraphNode_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | backendMethods head tail ih =>
    have history := sourceBackendMethodHistory_transactions storage head
    exact sourceBackendTransactions_trans history (ih (sourceBackendTransactions_projection storage history))

theorem sourceGraphBackendHistory_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceGraphBackendHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  sourceBackendTransactions_projection storage (sourceGraphBackendHistory_transactions storage run)

end LNF.Reducible.DfsD3
