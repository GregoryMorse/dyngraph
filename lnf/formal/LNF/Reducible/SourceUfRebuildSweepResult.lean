module

public import LNF.Reducible.SourceUfSweepReturn
import LNF.Reducible.SourceUfRebuildSweepInputs

public section

/-! Actual second rebuild statement: argument evaluation, complete normal sweep,
    actual tuple unpack and three receiver writes. Counters remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfRebuildSweepRun (self pred tree intervals reverse parents types lp forest tuple : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | rebuild {returned lpBound parentBound after : OwnedHeap}
      {values : List Value} {lpValue parentValue typeValue : Value}
      (evaluated : sourceUfSweepArguments before.heap self = some
        (.reference pred,.reference tree,.reference intervals,.reference reverse))
      (sweep : SourceUfSweepReturnRun pred tree intervals reverse parents types lp forest tuple before returned)
      (unpack : SourceUfTupleUnpackRun 3 tuple returned values)
      (lpLocal : values[0]? = some lpValue)
      (parentLocal : values[1]? = some parentValue)
      (typeLocal : values[2]? = some typeValue)
      (lpWrite : ownedTreeAttributeAssign returned self "lp" lpValue = some lpBound)
      (parentWrite : ownedTreeAttributeAssign lpBound self "loopParent" parentValue = some parentBound)
      (typeWrite : ownedTreeAttributeAssign parentBound self "looptype" typeValue = some after) :
      SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after

theorem sourceUfRebuild_sweepResultFields {before after : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple : Nat}
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    readAttribute after.heap (.reference self) "lp" = some (.reference lp) ∧
    readAttribute after.heap (.reference self) "loopParent" = some (.reference parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
  cases run with
  | @rebuild returned treeBound intervalBound after values treeValue intervalValue reverseValue evaluated sweep unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have returnedTyped := (sourceUfSweep_returnTuple sweep).1
    cases unpack with
    | unpack read length =>
      have actualValues := Object.array.inj (Option.some.inj (read.symm.trans returnedTyped))
      subst values
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at treeLocal intervalLocal reverseLocal
      subst treeValue; subst intervalValue; subst reverseValue
      have treeField : readAttribute treeBound.heap (.reference self) "lp" = some (.reference lp) := by
        rw [ufAttributeAssign_read treeWrite "lp"]; rfl
      have intervalField : readAttribute intervalBound.heap (.reference self) "loopParent" = some (.reference parents) := by
        rw [ufAttributeAssign_read intervalWrite "loopParent"]; rfl
      have reverseField : readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
        rw [ufAttributeAssign_read reverseWrite "looptype"]; rfl
      exact ⟨(ufAttributeAssign_namedFieldFrame (by decide : "lp" ≠ "looptype") reverseWrite).trans
        ((ufAttributeAssign_namedFieldFrame (by decide : "lp" ≠ "loopParent") intervalWrite).trans treeField),
        (ufAttributeAssign_namedFieldFrame (by decide : "loopParent" ≠ "looptype") reverseWrite).trans intervalField,reverseField⟩

private theorem assign_roleFrame {before after : OwnedHeap} {self token : Nat}
    {name : String} {value : Value}
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    RoleHeapFrame before.owners before.heap after.heap (.privateStorage token) := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap self <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rw [← actual]
  exact replaceOwned_roleFrame _ owned

private theorem assign_core {before after : OwnedHeap}
    {self token tree children intervals reverse : Nat} {name : String} {value : Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    BackendStorageCore after tree children intervals reverse := by
  have frame := assign_roleFrame owned run
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨clock⟩ := core.clock
  have result : BackendStorageCore ⟨after.heap,before.owners⟩ tree children intervals reverse :=
    ⟨by simpa only [StorageLive,owners] using ownedTreeAttributeAssign_live core.live run,
      treeFieldRegistry_heapFrame core.fields (frame tree .treeAttributes core.fields.owned (by simp)),
      childRegistry_afterRole core.children frame (by simp) (by intro node; simp),
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩
  simpa only [← owners] using result

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩

private theorem assign_storage {before after : OwnedHeap}
    {self token tree children intervals reverse graph : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  ⟨assign_core storage.core owned run,assign_graph storage.graph run⟩

theorem sourceUfRebuild_sweepStorage {before after : OwnedHeap}
    {self pred tree children intervals reverse succ parents types lp forest tuple token : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧
      after.owners self = some (.privateStorage token) := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have memory := (sourceUfSweep_returnMemory storage.core.live sweep).1
    have returned := sourceLnfPrivateMemory_callerStorage storage memory
    have returnedOwned := memory.owners _ _ owned
    have first : CallerGraphStorage _ _ _ _ _ _ _ :=
      ⟨assign_core returned.core returnedOwned lpWrite,
        assign_graph returned.successors lpWrite,assign_graph returned.predecessors lpWrite⟩
    have firstOwned : _ := returnedOwned
    rw [← ownedTreeAttributeAssign_owners lpWrite] at firstOwned
    have second : CallerGraphStorage _ _ _ _ _ _ _ :=
      ⟨assign_core first.core firstOwned parentWrite,
        assign_graph first.successors parentWrite,assign_graph first.predecessors parentWrite⟩
    have secondOwned : _ := firstOwned
    rw [← ownedTreeAttributeAssign_owners parentWrite] at secondOwned
    exact ⟨⟨assign_core second.core secondOwned typeWrite,
      assign_graph second.successors typeWrite,assign_graph second.predecessors typeWrite⟩,
      by simpa only [ownedTreeAttributeAssign_owners typeWrite] using secondOwned⟩

theorem sourceUfRebuild_dfsSweepStorage {before dfsAfter after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before pred)
    (owned : before.owners self = some (.privateStorage token))
    (predRead : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (dfsRun : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before dfsAfter)
    (sweepRun : SourceUfRebuildSweepRun self pred layout.tree intervals reverse parents types lp forest tuple dfsAfter after) :
    CallerGraphStorage after layout.tree layout.successors intervals reverse graph pred ∧
      after.owners self = some (.privateStorage token) ∧
      readAttribute after.heap (.reference self) "lp" = some (.reference lp) ∧
      readAttribute after.heap (.reference self) "loopParent" = some (.reference parents) ∧
      readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
  obtain ⟨storage,predStorage,dfsOwned,arguments⟩ :=
    sourceUfRebuild_sweepInputs live registry predRegistry owned predRead dfsRun
  have result := sourceUfRebuild_sweepStorage
    ⟨storage.core,storage.graph,predStorage⟩ dfsOwned sweepRun
  exact ⟨result.1,result.2,sourceUfRebuild_sweepResultFields sweepRun⟩

end LNF.Reducible.DfsD3
