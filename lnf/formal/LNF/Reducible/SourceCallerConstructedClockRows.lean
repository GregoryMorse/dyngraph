module

public import LNF.Reducible.SourceWholeRebuildVirtualInterval
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Completed native clock rows cover virtual and real semantic vertices.
    Times here are actual Int payloads; Nat bounds and reverse-clock semantic
    correspondence remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedClockRows {V : Type u}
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
    ∃ clockLayout : ClockLayout (Option V), ∃ pre post : Option V → Int,
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      Nonempty (TimestampStorage after.owners after.heap (.reference intervals) (.reference reverse)) ∧
      (∀ node, readSubscript after.heap (.reference intervals) (.integer (label node)) =
        some (.reference (clockLayout.cell node))) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, after.heap (clockLayout.cell node) = some (.array [.integer (pre node),.integer (post node)])) := by
  classical
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have virtual := sourceWholeRebuild_virtualCompletedInterval sourcedLive sourcedRegistry sourceTyped dictionaryTyped run
  have real := sourceRedSeqRegistration_wholeRebuildCompletedIntervals live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have rows : ∀ node : Option V, ∃ row : Nat × Int × Int,
      readSubscript after.heap (.reference intervals) (.integer (label node)) = some (.reference row.1) ∧
      after.owners row.1 = some (.intervalList (label node)) ∧
      after.heap row.1 = some (.array [.integer row.2.1,.integer row.2.2]) := by
    intro node
    cases node with
    | none =>
      obtain ⟨cell,start,finish,read,owner,typed⟩ := virtual
      exact ⟨(cell,start,finish),by simpa only [virtualLabel] using read,
        by simpa only [virtualLabel] using owner,typed⟩
    | some node =>
      obtain ⟨cell,start,finish,read,owner,typed⟩ := real node
      exact ⟨(cell,start,finish),read,owner,typed⟩
  let row := fun node => Classical.choose (rows node)
  have facts := fun node => Classical.choose_spec (rows node)
  let clockLayout : ClockLayout (Option V) := ⟨label,injective,intervals,reverse,(fun node => (row node).1)⟩
  exact ⟨clockLayout,(fun node => (row node).2.1),(fun node => (row node).2.2),rfl,rfl,rfl,
    storage.core.clock,(fun node => (facts node).1),(fun node => (facts node).2.1),(fun node => (facts node).2.2)⟩

end LNF.Reducible.DfsD3
