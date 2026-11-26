module

import LNF.Reducible.SourceCallerConstructedClockRows
public import LNF.Reducible.SourceWholeRebuildNatPayloads

public section

/-! Completed native clock rows have actual Nat-valued starts and posts
    for virtual and real vertices. Reverse-clock correspondence remains open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedNatClockRows {V : Type u}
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
    ∃ clockLayout : ClockLayout (Option V), ∃ pre post : Option V → Nat,
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      Nonempty (TimestampStorage after.owners after.heap (.reference intervals) (.reference reverse)) ∧
      (∀ node, readSubscript after.heap (.reference intervals) (.integer (label node)) =
        some (.reference (clockLayout.cell node))) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, after.heap (clockLayout.cell node) = some (.array [.integer (Int.ofNat (pre node)),.integer (Int.ofNat (post node))])) := by
  classical
  obtain ⟨clockLayout,oldPre,oldPost,labelSame,intervalSame,reverseSame,storage,reads,owners,oldArrays⟩ :=
    sourceRedSeqRegistration_constructedClockRows live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have payloads := sourceWholeRebuild_completedNatPayloads sourcedLive sourcedRegistry run
  have rows : ∀ node : Option V, ∃ times : Nat × Nat,
      after.heap (clockLayout.cell node) = some (.array [.integer (Int.ofNat times.1),.integer (Int.ofNat times.2)]) := by
    intro node
    have read : readSubscript after.heap (.reference intervals) (.integer (label node)) =
        some (.reference (clockLayout.cell node)) := reads node
    obtain ⟨cell,start,post,reference,array⟩ := payloads (label node) _ read
    have same : clockLayout.cell node = cell := Value.reference.inj reference
    exact ⟨(start,post),by simpa only [same] using array⟩
  let times := fun node => Classical.choose (rows node)
  exact ⟨clockLayout,(fun node => (times node).1),(fun node => (times node).2),
    labelSame,intervalSame,reverseSame,storage,reads,owners,(fun node => Classical.choose_spec (rows node))⟩

end LNF.Reducible.DfsD3
