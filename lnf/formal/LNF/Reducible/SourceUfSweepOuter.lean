module

public import LNF.Reducible.SourceUfSweepHeader

public section

/-! Actual UF outer traversal: reverse indices, skip, header, parent write then
ordered union. False is the ValueError escape; the final return is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfSweepUnionRowsRun (self parents : Nat) (head : Int) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfSweepUnionRowsRun self parents head [] state state
  | next {node : Int} {rest : List Int} {before united after : OwnedHeap} {written : Heap}
      (write : dictionaryWrite before.heap (.reference parents) node (.integer head) = some written)
      (union : SourceOfflineDsuOrderedUnionRun self head node ⟨written,before.owners⟩ united)
      (tail : SourceUfSweepUnionRowsRun self parents head rest united after) :
      SourceUfSweepUnionRowsRun self parents head (node :: rest) before after

private theorem unionRows_memory {origin before after : OwnedHeap} {self parents : Nat}
    {head : Int} {nodes : List Int}
    (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (parentsFresh : origin.heap parents = none)
    (run : SourceUfSweepUnionRowsRun self parents head nodes before after) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | next write union tail ih =>
    exact ih (sourceOfflineDsuOrderedUnionRun_memory
      (sourceOfflinePrivateMemory_dictionaryWrite memory parentsFresh write (by trivial)) selfFresh union)

inductive SourceUfSweepOuterRun (self pred tree intervals reverse parents types : Nat) :
    List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) :
      SourceUfSweepOuterRun self pred tree intervals reverse parents types [] state state true
  | skip {index head : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (read : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some true)
      (tail : SourceUfSweepOuterRun self pred tree intervals reverse parents types rest before after accepted) :
      SourceUfSweepOuterRun self pred tree intervals reverse parents types (index :: rest) before after accepted
  | reject {index head : Int} {rest : List Int} {before after : OwnedHeap} {body : Nat}
      (read : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some false)
      (header : SourceUfSweepHeaderRun self pred tree intervals types head before body after false) :
      SourceUfSweepOuterRun self pred tree intervals reverse parents types (index :: rest) before after false
  | next {index head : Int} {rest nodes : List Int} {before scanned united after : OwnedHeap}
      {body : Nat} {accepted : Bool}
      (read : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some false)
      (header : SourceUfSweepHeaderRun self pred tree intervals types head before body scanned true)
      (enumerate : deletionSetInts scanned.heap (.reference body) = some nodes)
      (unions : SourceUfSweepUnionRowsRun self parents head nodes scanned united)
      (tail : SourceUfSweepOuterRun self pred tree intervals reverse parents types rest united after accepted) :
      SourceUfSweepOuterRun self pred tree intervals reverse parents types (index :: rest) before after accepted

theorem sourceUfSweep_outerRunMemory {origin before after : OwnedHeap}
    {self pred tree intervals reverse parents types : Nat} {indices : List Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (parentsFresh : origin.heap parents = none)
    (typesFresh : origin.heap types = none)
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices before after accepted) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | skip read guard tail ih => exact ih memory
  | reject read guard header =>
    exact (sourceUfSweep_headerRunMemory memory selfFresh typesFresh header).1
  | next read guard header enumerate unions tail ih =>
    exact ih (unionRows_memory
      (sourceUfSweep_headerRunMemory memory selfFresh typesFresh header).1 selfFresh parentsFresh unions)

inductive SourceUfSweepTraversalRun (pred tree intervals reverse parents types self forest : Nat)
    (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | traverse {prefixed after : OwnedHeap} {indices : List Int} {accepted : Bool}
      (prefixRun : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before prefixed)
      (keys : sourceOfflineDictKeys prefixed.heap reverse = some indices)
      (outer : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices.reverse prefixed after accepted) :
      SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before after accepted

theorem sourceUfSweep_traversalMemory {before after : OwnedHeap}
    {pred tree intervals reverse parents types self forest : Nat} {accepted : Bool}
    (live : StorageLive before)
    (run : SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before after accepted) :
    SourceOfflinePrivateMemory before after ∧ before.heap parents = none ∧
      before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none := by
  cases run with
  | traverse prefixRun keys outer =>
    have first := sourceUfSweep_seedDsuPrivateMemory live prefixRun
    exact ⟨sourceUfSweep_outerRunMemory first.1 first.2.2.2.1 first.2.1 first.2.2.1 outer,
      first.2⟩

end LNF.Reducible.DfsD3
