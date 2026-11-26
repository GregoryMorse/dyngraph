module

import LNF.Reducible.SourceCallerConstructedNatClockRows
public import LNF.Reducible.SourceCallerConstructedReverseReads

public section

/-! The actual caller supplies every observation required by ClockEventMemory.
    This certificate reads intervals and reverse entries. It does not certify
    timestamp order/correspondence or unused time/window control fields. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceReverseNodeReadDomain_decodedReads {N : Type u} {heap : Heap}
    {reverse : Nat} {label : N → Int}
    (domain : SourceReverseNodeReadDomain heap reverse label) :
    ∃ decoded : Nat → Option N, ∀ stamp : Nat,
      readSubscript heap (.reference reverse) (.integer stamp) = encodedClockNode label (decoded stamp) := by
  classical
  have observations : ∀ stamp : Nat, ∃ node : Option N,
      readSubscript heap (.reference reverse) (.integer stamp) = encodedClockNode label node := by
    intro stamp
    cases read : readSubscript heap (.reference reverse) (.integer stamp) with
    | none => exact ⟨none,by simp [encodedClockNode,read]⟩
    | some value =>
      obtain ⟨node,equal⟩ := domain stamp value read
      exact ⟨some node,by simp [encodedClockNode,read,equal]⟩
  exact ⟨(fun stamp => Classical.choose (observations stamp)),fun stamp => Classical.choose_spec (observations stamp)⟩

theorem sourceRedSeqRegistration_constructedClockMemory {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ clockLayout : ClockLayout (Option V), ∃ clock : HybridClock (Option V),
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      ClockEventMemory after clockLayout clock ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) := by
  classical
  obtain ⟨clockLayout,pre,post,labelSame,intervalSame,reverseSame,storage,reads,owners,arrays⟩ :=
    sourceRedSeqRegistration_constructedNatClockRows live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  have domain := sourceRedSeqRegistration_constructedReverseNodeReads live rootLabel virtualLabel injective covered
    init registration seed sourceArgument run
  obtain ⟨decoded,decodedReads⟩ := sourceReverseNodeReadDomain_decodedReads domain
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have reverseType : ∃ entries keys, after.heap reverse = some (.dictionary entries keys) := by
    cases run with
    | rebuild setup seed loop returnTuple =>
      have initial := (sourceBackendSeed_dictionaryTypes seed).2
      have current := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seed
      exact dictionaryType_allocate (maintainedHistory_dictionaryType initial (sourceRebuildWhile_history current loop)) returnTuple
  let clock : HybridClock (Option V) := ⟨pre,post,decoded,0,0,0⟩
  refine ⟨clockLayout,clock,labelSame,intervalSame,reverseSame,?_,owners⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [intervalSame,reverseSame] using storage
  · intro node
    simpa only [intervalSame,labelSame] using reads node
  · intro node
    change after.heap (clockLayout.cell node) = some (.array [.integer (pre node : Int),.integer (post node : Int)])
    exact arrays node
  · simpa only [reverseSame] using reverseType
  · intro stamp
    simpa only [reverseSame,labelSame] using decodedReads stamp

end LNF.Reducible.DfsD3
