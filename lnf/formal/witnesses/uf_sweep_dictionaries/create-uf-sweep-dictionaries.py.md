from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfSweepDictionaries.lean')
p.write_text('''import LNF.Reducible.SourceUfSweepOuter
import LNF.Reducible.SourceUfRowEntryFrames
import LNF.Reducible.SourceDfsCallerReadFrames

/-! Dictionary typing through actual UF sweep steps, including both verdicts.
    Contents may change. No endpoint typing/frame premise or private-memory oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private def Dict (heap : Heap) (address : Nat) : Prop :=
  ∃ entries order, heap address = some (.dictionary entries order)

private theorem set_dict {before after : Heap} {address : Nat}
    {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (typed : Dict before address)
    (run : SourceNativeGraphSetRun method before receiver value after) : Dict after address := by
  rcases typed with ⟨entries,order,typed⟩
  exact ⟨entries,order,(sourceNativeGraphSetRun_nonSetFrame run address _ typed trivial).trans typed⟩

private theorem alloc_dict {before after : OwnedHeap} {address target : Nat}
    {role : StorageRole} {object : Object} (typed : Dict before.heap address)
    (run : allocateOwned before target role object = some after) : Dict after.heap address := by
  rcases typed with ⟨entries,order,typed⟩
  exact ⟨entries,order,(allocateOwned_existingObjects run address _ typed).trans typed⟩

private theorem write_dict {before after : Heap} {address target : Nat} {key : Int} {value : Value}
    (typed : Dict before address)
    (run : dictionaryWrite before (.reference target) key value = some after) : Dict after address := by
  rcases typed with ⟨entries,order,typed⟩
  by_cases same : address = target
  · subst target
    exact ⟨_,_,dictionaryWrite_dictionary _ _ _ _ _ _ _ typed run⟩
  · exact ⟨entries,order,(dictionaryWrite_addressFrame run same).trans typed⟩

private theorem find_dict {before after : OwnedHeap} {address self : Nat} {key value : Int}
    (typed : Dict before.heap address) (run : SourceOfflineDsuFindRun self key before value after) :
    Dict after.heap address := by
  rcases typed with ⟨entries,order,typed⟩
  exact ⟨entries,order,(sourceUfDsuFind_dictionaryFrame typed run).trans typed⟩

private theorem union_dict {before after : OwnedHeap} {address self : Nat} {key value : Int}
    (typed : Dict before.heap address) (run : SourceOfflineDsuOrderedUnionRun self key value before after) :
    Dict after.heap address := by
  rcases typed with ⟨entries,order,typed⟩
  exact ⟨entries,order,(sourceUfDsuOrderedUnion_dictionaryFrame typed run).trans typed⟩

private theorem seed_dict {before after : OwnedHeap} {address self tree intervals work : Nat}
    {head : Int} {nodes : List Int} (typed : Dict before.heap address)
    (run : SourceOfflineSeedRun self tree intervals work head nodes before after) : Dict after.heap address := by
  induction run with
  | done => exact typed
  | skip guard tail ih => exact ih typed
  | add guard find add tail ih => exact ih (set_dict (find_dict typed find) add)

private theorem enqueue_dict {before after : OwnedHeap} {address body work : Nat} {prime head : Int}
    (typed : Dict before.heap address) (run : SourceUfSweepEnqueueRun body work prime head before after) :
    Dict after.heap address := by
  cases run with
  | skip => exact typed
  | add guard call => exact set_dict typed call

private theorem scan_dict {before after : OwnedHeap} {address self tree intervals body work : Nat}
    {head node : Int} {nodes : List Int} {accepted : Bool} (typed : Dict before.heap address)
    (run : SourceUfSweepPredScanRun self tree intervals body work head node nodes before after accepted) :
    Dict after.heap address := by
  induction run with
  | done => exact typed
  | skip guard tail ih => exact ih typed
  | reject guard find ancestor => exact find_dict typed find
  | next guard find ancestor enqueue tail ih => exact ih (enqueue_dict (find_dict typed find) enqueue)

private theorem pop_dict {before after : OwnedHeap} {address work : Nat} {node : Int}
    (typed : Dict before.heap address) (run : SourceLnfSetPopRun work before node after) :
    Dict after.heap address := by
  cases run with
  | pop remove => exact set_dict typed remove

private theorem work_dict {before after : OwnedHeap} {address self pred tree intervals body work : Nat}
    {head : Int} {accepted : Bool} (typed : Dict before.heap address)
    (run : SourceUfSweepWorkLoopRun self pred tree intervals body work head before after accepted) :
    Dict after.heap address := by
  induction run with
  | done => exact typed
  | reject length nonempty pop add enumerate scan =>
    exact scan_dict (set_dict (pop_dict typed pop) add) scan
  | next length nonempty pop add enumerate scan tail ih =>
    exact ih (scan_dict (set_dict (pop_dict typed pop) add) scan)

private theorem selfMark_dict {before after : OwnedHeap} {address work types : Nat} {head : Int}
    (typed : Dict before.heap address) (run : SourceUfSweepSelfMarkRun work types head before after) :
    Dict after.heap address := by
  cases run with
  | absent => exact typed
  | present guard remove write => exact write_dict (set_dict typed remove) write

private theorem reducibleMark_dict {before after : OwnedHeap} {address work types : Nat} {head : Int}
    (typed : Dict before.heap address) (run : SourceUfSweepReducibleMarkRun work types head before after) :
    Dict after.heap address := by
  cases run with
  | empty => exact typed
  | nonempty guard positive write => exact write_dict typed write

theorem sourceUfSweep_headerDictionary {before after : OwnedHeap}
    {address self pred tree intervals types body : Nat} {head : Int} {accepted : Bool}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfSweepHeaderRun self pred tree intervals types head before body after accepted) :
    ∃ entries order, after.heap address = some (.dictionary entries order) := by
  cases run with
  | header allocateBody enumerate allocateWork seeds markSelf markReducible loop =>
    exact work_dict (reducibleMark_dict (selfMark_dict
      (seed_dict (alloc_dict (alloc_dict ⟨_,_,typed⟩ allocateBody) allocateWork) seeds)
      markSelf) markReducible) loop

private theorem rows_dict {before after : OwnedHeap} {address self parents : Nat}
    {head : Int} {nodes : List Int} (typed : Dict before.heap address)
    (run : SourceUfSweepUnionRowsRun self parents head nodes before after) : Dict after.heap address := by
  induction run with
  | done => exact typed
  | next write union tail ih => exact ih (union_dict (write_dict typed write) union)

theorem sourceUfSweep_outerDictionary {before after : OwnedHeap}
    {address self pred tree intervals reverse parents types : Nat} {indices : List Int} {accepted : Bool}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices before after accepted) :
    ∃ entries order, after.heap address = some (.dictionary entries order) := by
  induction run generalizing entries order with
  | done => exact ⟨_,_,typed⟩
  | skip read guard tail ih => exact ih typed
  | reject read guard header => exact sourceUfSweep_headerDictionary typed header
  | next read guard header enumerate unions tail ih =>
    rcases sourceUfSweep_headerDictionary typed header with ⟨entries,order,scanned⟩
    rcases rows_dict ⟨_,_,scanned⟩ unions with ⟨entries,order,united⟩
    exact ih united

theorem sourceUfSweep_outerParentTypeDictionaries {before after : OwnedHeap}
    {self pred tree intervals reverse parents types : Nat} {indices : List Int} {accepted : Bool}
    {parentEntries typeEntries : Int → Option Value} {parentOrder typeOrder : List Int}
    (parentTyped : before.heap parents = some (.dictionary parentEntries parentOrder))
    (typeTyped : before.heap types = some (.dictionary typeEntries typeOrder))
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices before after accepted) :
    (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap types = some (.dictionary entries order)) := by
  exact ⟨sourceUfSweep_outerDictionary parentTyped run,sourceUfSweep_outerDictionary typeTyped run⟩

end LNF.Reducible.DfsD3
''')
