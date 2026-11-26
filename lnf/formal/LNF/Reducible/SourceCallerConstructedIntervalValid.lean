module

public import LNF.Reducible.SourceRebuildIntervalValidLoop
public import LNF.Reducible.SourceCallerConstructedClockBounds

public section

/-! Exact paper interval_valid for the actual fixed-vertex native caller rebuild.
No Jungle or desired AFTER ordering is assumed. Other Jungle clauses remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceIntervalPayloadValidBelow_natIntervalValid {heap : Heap} {cell pre post : Nat} {ceiling : Int}
    (payload : SourceIntervalPayloadValidBelow heap (.reference cell) ceiling)
    (typed : heap cell = some (.array [.integer (Int.ofNat pre),.integer (Int.ofNat post)])) :
    pre < post := by
  obtain ⟨address,start,finish,reference,array,startBound,postBound⟩ := payload
  have same : cell = address := Value.reference.inj reference
  subst address
  have equal := array.symm.trans typed
  cases finish with
  | none => simp [sourceIntervalPostValue] at equal
  | some stamp =>
    have bound := (postBound stamp rfl).1
    simp [sourceIntervalPostValue] at equal
    omega

theorem sourceRedSeqRegistration_constructedIntervalValid {V : Type u}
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
      SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals reverse (clock.time : Int) ∧
      1 ≤ clock.time ∧ (∀ node, clock.pre node < clock.time ∧ clock.post node < clock.time) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, clock.pre node < clock.post node) := by
  obtain ⟨clockLayout,clock,labelSame,intervalSame,reverseSame,memory,trace,positive,bounds,owners⟩ :=
    sourceRedSeqRegistration_constructedBoundedClockMemory live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨controls,constructed,looped,finalTime,returnedTuple,setup,initial,loop,returnTuple,monotone,valid⟩ :=
    sourceWholeRebuild_intervalValid sourcedLive sourcedRegistry run
  refine ⟨clockLayout,clock,labelSame,intervalSame,reverseSame,memory,trace,positive,bounds,owners,?_⟩
  intro node
  have read : readSubscript after.heap (.reference intervals) (.integer (label node)) = some (.reference (clockLayout.cell node)) :=
    by simpa only [intervalSame,labelSame] using memory.cellRead node
  exact sourceIntervalPayloadValidBelow_natIntervalValid (valid (label node) _ read) (memory.cells node)

end LNF.Reducible.DfsD3
