module

public import LNF.Reducible.SourceRebuildIntervalPayloadLoop
import LNF.Reducible.SourceCallerRebuildContinuation
import LNF.Reducible.SourceRebuildSetupContinuation

public section

/-! Empty native clock construction derives the initial payload invariant;
whole rebuild and actual fixed-vertex caller compose it without AFTER premises.
The optional post must still be discharged by executed exit conservation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceBackendSeed_intervalPayloadShape {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceIntervalPayloadShape after.heap intervals := by
  cases run with
  | seed tree clock =>
    cases clock with
    | dictionaries interval rev =>
      have empty := (allocateOwned_new_role interval).2
      have frame := allocateOwned_existingObjects rev _ _ empty
      intro node value read
      simp [readSubscript,frame,empty] at read

theorem sourceWholeRebuild_intervalPayloadShape {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    SourceIntervalPayloadShape after.heap intervals := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have initialShape := sourceBackendSeed_intervalPayloadShape seed
    have stackOwned := sourceRebuildSetupSeed_stackOwner live setup seed
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have childField : readAttribute constructed.heap (.reference layout.tree) "succ" = some (.reference layout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have shape := sourceRebuildWhile_intervalPayloadShape storage stackOwned childField initialShape loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := allocateOwned_existingObjects returnTuple _ _ typed
    intro node value read
    have previous : readSubscript looped.heap (.reference intervals) (.integer node) = some value :=
      by simpa only [readSubscript,dictionaryFrame] using read
    obtain ⟨address,start,post,reference,array⟩ := shape node value previous
    exact ⟨address,start,post,reference,(allocateOwned_existingObjects returnTuple _ _ array).trans array⟩

theorem sourceRedSeqRegistration_wholeRebuildIntervalPayloads {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {stateLayout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {root : V} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun stateLayout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop stateLayout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label stateLayout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none sourced after) :
    ∀ node : V, ∃ cell start post,
      readSubscript after.heap (.reference intervals) (.integer (label (some node))) = some (.reference cell) ∧
      after.owners cell = some (.intervalList (label (some node))) ∧
      after.heap cell = some (.array [.integer start,sourceIntervalPostValue post]) := by
  have references := sourceRedSeqRegistration_wholeRebuildIntervalReferences live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have shape := sourceWholeRebuild_intervalPayloadShape sourcedLive sourcedRegistry run
  intro node
  obtain ⟨cell,read,owned⟩ := references node
  obtain ⟨address,start,post,reference,array⟩ := shape (label (some node)) (.reference cell) read
  have same : cell = address := Value.reference.inj reference
  subst address
  exact ⟨cell,start,post,read,owned,array⟩

end LNF.Reducible.DfsD3
