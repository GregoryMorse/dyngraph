module

public import LNF.Reducible.SourceLnfMaintainedWrites

public section

/-! Literal commit count arithmetic, repeated type guards, stale-header and
    ordinary records. Each loop reads current record/body operands and emits
    the SAME actual maintained-write history. Iterator erasure is qualified. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCountAdjustRun (counts index : Nat) (delta : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | adjust {after : Heap} {old : Int}
      (read : readSubscript before.heap (.reference counts) (.integer (Int.ofNat index)) = some (.integer old))
      (write : arraySet before.heap (.reference counts) index (.integer (old + delta)) = some after) :
      SourceLnfCountAdjustRun counts index delta before ⟨after,before.owners⟩

theorem sourceLnfCountAdjustRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {index : Nat} {delta : Int}
    (run : SourceLnfCountAdjustRun layout.counts index delta before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | adjust read write => exact .step (.count write) (.done _)

def sourceLnfCommitPromoteGuard (heap : Heap) (types : Nat) (head : Int) : Option Bool := do
  let first ← readSubscript heap (.reference types) (.integer head)
  if first = .integer 0 then return true
  let second ← readSubscript heap (.reference types) (.integer head)
  return second = .integer 3

def sourceLnfCommitSelfGuard (heap : Heap) (types : Nat) (head : Int) : Option Bool := do
  let kind ← readSubscript heap (.reference types) (.integer head)
  return kind = .integer 3

inductive SourceLnfCommitPromoteRun (counts types : Nat) (head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | unchanged (guard : sourceLnfCommitPromoteGuard before.heap types head = some false) : SourceLnfCommitPromoteRun counts types head before before
  | nonself {typed : Heap} {after : OwnedHeap}
      (guard : sourceLnfCommitPromoteGuard before.heap types head = some true)
      (self : sourceLnfCommitSelfGuard before.heap types head = some false)
      (kind : dictionaryWrite before.heap (.reference types) head (.integer 1) = some typed)
      (count : SourceLnfCountAdjustRun counts 1 1 ⟨typed,before.owners⟩ after) : SourceLnfCommitPromoteRun counts types head before after
  | self {counted after : OwnedHeap} {typed : Heap}
      (guard : sourceLnfCommitPromoteGuard before.heap types head = some true)
      (self : sourceLnfCommitSelfGuard before.heap types head = some true)
      (removeSelf : SourceLnfCountAdjustRun counts 0 (-1) before counted)
      (kind : dictionaryWrite counted.heap (.reference types) head (.integer 1) = some typed)
      (count : SourceLnfCountAdjustRun counts 1 1 ⟨typed,counted.owners⟩ after) : SourceLnfCommitPromoteRun counts types head before after

theorem sourceLnfCommitPromoteRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {head : Int}
    (run : SourceLnfCommitPromoteRun layout.counts layout.types head before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | unchanged => exact .done _
  | nonself guard self kind count => exact .step (.kind kind) (sourceLnfCountAdjustRun_history count)
  | self guard self removeSelf kind count =>
    exact sourceLnfMaintainedWriteHistory_trans (sourceLnfCountAdjustRun_history removeSelf)
      (.step (.kind kind) (sourceLnfCountAdjustRun_history count))

inductive SourceLnfCommitBodyRun (heads headers : Nat) : Option Int → List Int → OwnedHeap → OwnedHeap → Prop where
  | done (head : Option Int) (state : OwnedHeap) : SourceLnfCommitBodyRun heads headers head [] state state
  | lift {node : Int} {rest : List Int} {before after : OwnedHeap} {written : Heap} {value : Value}
      (read : readSubscript before.heap (.reference heads) (.integer node) = some value)
      (write : dictionaryWrite before.heap (.reference headers) node value = some written)
      (tail : SourceLnfCommitBodyRun heads headers none rest ⟨written,before.owners⟩ after) :
      SourceLnfCommitBodyRun heads headers none (node :: rest) before after
  | assign {head node : Int} {rest : List Int} {before after : OwnedHeap} {written : Heap}
      (write : dictionaryWrite before.heap (.reference headers) node (.integer head) = some written)
      (tail : SourceLnfCommitBodyRun heads headers (some head) rest ⟨written,before.owners⟩ after) :
      SourceLnfCommitBodyRun heads headers (some head) (node :: rest) before after

theorem sourceLnfCommitBodyRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {heads : Nat} {head : Option Int} {nodes : List Int}
    (run : SourceLnfCommitBodyRun heads layout.headers head nodes before after) : SourceLnfMaintainedWriteHistory layout before after := by
  induction run with
  | done => exact .done _
  | lift read write tail ih => exact .step (.header write) ih
  | assign write tail ih => exact .step (.header write) ih

inductive SourceLnfCommitRecordRun (heads counts headers types : Nat) (record : Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | lift {body : Value} {nodes : List Int} {after : OwnedHeap}
      (unpack : SourceLnfCommittedUnpackRun before.heap record .none body)
      (enumerate : deletionSetInts before.heap body = some nodes)
      (loop : SourceLnfCommitBodyRun heads headers none nodes before after) : SourceLnfCommitRecordRun heads counts headers types record before after
  | ordinary {head : Int} {body : Value} {nodes : List Int} {promoted after : OwnedHeap}
      (unpack : SourceLnfCommittedUnpackRun before.heap record (.integer head) body)
      (promote : SourceLnfCommitPromoteRun counts types head before promoted)
      (enumerate : deletionSetInts promoted.heap body = some nodes)
      (loop : SourceLnfCommitBodyRun heads headers (some head) nodes promoted after) : SourceLnfCommitRecordRun heads counts headers types record before after

theorem sourceLnfCommitRecordRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {heads : Nat} {record : Value}
    (run : SourceLnfCommitRecordRun heads layout.counts layout.headers layout.types record before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | lift unpack enumerate loop => exact sourceLnfCommitBodyRun_history loop
  | ordinary unpack promote enumerate loop =>
    exact sourceLnfMaintainedWriteHistory_trans
      (sourceLnfCommitPromoteRun_history promote) (sourceLnfCommitBodyRun_history loop)

inductive SourceLnfCommitRecordListRun (heads counts headers types : Nat) : List Value → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfCommitRecordListRun heads counts headers types [] state state
  | step {record : Value} {rest : List Value} {before middle after : OwnedHeap}
      (head : SourceLnfCommitRecordRun heads counts headers types record before middle)
      (tail : SourceLnfCommitRecordListRun heads counts headers types rest middle after) : SourceLnfCommitRecordListRun heads counts headers types (record :: rest) before after

theorem sourceLnfCommitRecordListRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {heads : Nat} {records : List Value}
    (run : SourceLnfCommitRecordListRun heads layout.counts layout.headers layout.types records before after) : SourceLnfMaintainedWriteHistory layout before after := by
  induction run with
  | done => exact .done _
  | step head tail ih => exact sourceLnfMaintainedWriteHistory_trans (sourceLnfCommitRecordRun_history head) ih

end LNF.Reducible.DfsD3
