module

public import LNF.Reducible.SourceRebuildClockLoopBounds
import LNF.Reducible.SourceCallerConstructedClockMemory
import LNF.Reducible.SourceCallerConstructedNatClockRows
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Actual caller rows are bounded by the clock of their executed native rebuild. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceWholeRebuildClockTrace (before after : OwnedHeap) (layout : TreeConstructorLayout)
    (sources graph allsources stack visited intervals reverse : Nat) (time : Int) : Prop :=
  ∃ controls constructed looped returnedTuple,
    SourceRebuildSetupRun sources graph allsources stack visited before controls ∧
    SourceBackendSeedRun layout 0 false false intervals reverse controls constructed ∧
    SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
      1 constructed time looped ∧
    allocateOwned looped returnedTuple (.privateStorage 14)
      (.array [.reference layout.tree,.reference intervals,.reference reverse]) = some after

theorem sourceIntervalPayloadBelow_natRowBounds {heap : Heap} {cell pre post : Nat} {ceiling : Int}
    (payload : SourceIntervalPayloadBelow heap (.reference cell) ceiling)
    (typed : heap cell = some (.array [.integer (Int.ofNat pre),.integer (Int.ofNat post)])) :
    (pre : Int) < ceiling ∧ (post : Int) < ceiling := by
  obtain ⟨address,start,finish,reference,array,startBound,postBound⟩ := payload
  have same : cell = address := Value.reference.inj reference
  subst address
  have equal := array.symm.trans typed
  cases finish with
  | none => simp [sourceIntervalPostValue] at equal
  | some stamp =>
    have bound := postBound stamp rfl
    simp [sourceIntervalPostValue] at equal
    omega

theorem sourceRedSeqRegistration_constructedClockBounds {V : Type u}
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
    ∃ clockLayout : ClockLayout (Option V), ∃ pre post : Option V → Nat, ∃ ceiling : Nat,
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals reverse (ceiling : Int) ∧
      1 ≤ ceiling ∧
      (∀ node, readSubscript after.heap (.reference intervals) (.integer (label node)) = some (.reference (clockLayout.cell node))) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, after.heap (clockLayout.cell node) = some (.array [.integer (Int.ofNat (pre node)),.integer (Int.ofNat (post node))])) ∧
      (∀ node, pre node < ceiling ∧ post node < ceiling) := by
  obtain ⟨clockLayout,pre,post,labelSame,intervalSame,reverseSame,storage,reads,owners,arrays⟩ :=
    sourceRedSeqRegistration_constructedNatClockRows live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨controls,constructed,looped,finalTime,returnedTuple,setup,initial,loop,returnTuple,positive,bounds⟩ :=
    sourceWholeRebuild_clockEntryBounds sourcedLive sourcedRegistry run
  have finalNonnegative : 0 ≤ finalTime := by omega
  have castTime : (finalTime.toNat : Int) = finalTime := Int.toNat_of_nonneg finalNonnegative
  refine ⟨clockLayout,pre,post,finalTime.toNat,labelSame,intervalSame,reverseSame,?_,?_,reads,owners,arrays,?_⟩
  · rw [castTime]
    exact ⟨controls,constructed,looped,returnedTuple,setup,initial,loop,returnTuple⟩
  · omega
  · intro node
    have rowBounds := sourceIntervalPayloadBelow_natRowBounds (bounds (label node) _ (reads node)) (arrays node)
    omega

theorem sourceRedSeqRegistration_constructedBoundedClockMemory {V : Type u}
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
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) := by
  classical
  obtain ⟨clockLayout,pre,post,ceiling,labelSame,intervalSame,reverseSame,trace,positive,reads,owners,arrays,bounds⟩ :=
    sourceRedSeqRegistration_constructedClockBounds live rootLabel virtualLabel injective covered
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
  let clock : HybridClock (Option V) := ⟨pre,post,decoded,ceiling,0,0⟩
  refine ⟨clockLayout,clock,labelSame,intervalSame,reverseSame,?_,trace,positive,bounds,owners⟩
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1.core.clock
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
