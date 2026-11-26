module

public import LNF.Reducible.SourceRebuildRootPreparation

public section

/-! Actual initial stack payload is produced by setup, protected through seed,
    and decoded by the literal pop/unpack. No AFTER reads are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildSetup_initialStack {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    ∃ tuple, after.owners tuple = some (.privateStorage 12) ∧
      after.heap tuple = some (.array [.integer 0,.none]) ∧
      after.owners stack = some (.privateStorage 2) ∧
      after.heap stack = some (.array [.reference tuple]) ∧
      stack ≠ tuple ∧ stack ≠ allsources := by
  obtain ⟨afterLive,rootOwner⟩ := sourceRebuildSetup_rootListOwned live run
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have live2 := allocateOwned_live live1 concatenate
    have live3 := allocateOwned_live live2 initialTuple
    have live4 := allocateOwned_live live3 initialStack
    have tupleOwner := (allocateOwned_new_role initialTuple).1
    have tupleTyped := (allocateOwned_new_role initialTuple).2
    have tupleOwner4 := (allocateOwned_old_frame live3 tupleOwner initialStack).2.trans tupleOwner
    have tupleTyped4 := (allocateOwned_existingObjects initialStack _ _ tupleTyped).trans tupleTyped
    have tupleOwner5 := (allocateOwned_old_frame live4 tupleOwner4 initialVisited).2.trans tupleOwner4
    have tupleTyped5 := (allocateOwned_existingObjects initialVisited _ _ tupleTyped4).trans tupleTyped4
    have stackOwner := (allocateOwned_new_role initialStack).1
    have stackTyped := (allocateOwned_new_role initialStack).2
    have stackOwner5 := (allocateOwned_old_frame live4 stackOwner initialVisited).2.trans stackOwner
    have stackTyped5 := (allocateOwned_existingObjects initialVisited _ _ stackTyped).trans stackTyped
    refine ⟨_,tupleOwner5,tupleTyped5,stackOwner5,stackTyped5,?_,?_⟩
    · intro same
      rw [same,tupleOwner5] at stackOwner5
      cases stackOwner5
    · intro same
      rw [same,rootOwner] at stackOwner5
      cases stackOwner5

theorem sourceBackendSeed_privateFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (live : StorageLive before)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    StorageLive after ∧ PrivateStorageFrame before after := by
  cases run with
  | seed tree clock =>
    obtain ⟨fields,constructedLive,children,frame⟩ := sourceTreeConstructor_joint live tree
    cases clock with
    | dictionaries interval rev =>
      have middleLive := allocateOwned_live constructedLive interval
      exact ⟨allocateOwned_live middleLive rev,
        privateStorageFrame_trans (privateStorageFrame_trans frame
          (privateStorageFrame_allocation constructedLive interval))
          (privateStorageFrame_allocation middleLive rev)⟩

theorem sourceRebuildSetupSeed_initialStack {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    ∃ tuple, constructed.heap tuple = some (.array [.integer 0,.none]) ∧
      constructed.heap stack = some (.array [.reference tuple]) ∧
      stack ≠ tuple ∧ stack ≠ allsources := by
  obtain ⟨controlsLive,owner⟩ := sourceRebuildSetup_rootListOwned live setup
  obtain ⟨tuple,tupleOwner,tupleTyped,stackOwner,stackTyped,different,rootDifferent⟩ :=
    sourceRebuildSetup_initialStack live setup
  obtain ⟨constructedLive,frame⟩ := sourceBackendSeed_privateFrame controlsLive seed
  exact ⟨tuple,(frame tuple 12 tupleOwner).1.trans tupleTyped,
    (frame stack 2 stackOwner).1.trans stackTyped,different,rootDifferent⟩

theorem sourceRebuildSetupSeed_firstPopRoot {before controls constructed : OwnedHeap}
    {popped : Heap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    {tuple pre : Value} {node : Int}
    (live : StorageLive before)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (pop : arrayPopLast constructed.heap (.reference stack) = some (tuple,popped))
    (nodeRead : readSubscript popped tuple (.integer 0) = some (.integer node))
    (preRead : readSubscript popped tuple (.integer 1) = some pre) :
    node = 0 ∧ pre = .none ∧ popped stack = some (.array []) ∧
      popped allsources = some (.array
        (sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer)) := by
  obtain ⟨controlsLive,rootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
  have contents := sourceRebuildSetup_rootListContents sourceTyped dictionaryTyped setup
  have constructedContents := sourceBackendSeed_privateArrayContents controlsLive rootOwner contents seed
  obtain ⟨address,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
  have popSame : tuple = .reference address ∧ popped = replaceObject constructed.heap stack (.array []) := by
    have equal : (Value.reference address, replaceObject constructed.heap stack (.array [])) = (tuple,popped) := by
      simpa [arrayPopLast,stackTyped] using pop
    exact ⟨(Prod.mk.inj equal).1.symm,(Prod.mk.inj equal).2.symm⟩
  obtain ⟨rfl,rfl⟩ := popSame
  have tupleFrame := replaceObject_other constructed.heap stack address (.array []) (Ne.symm different)
  have rootFrame := replaceObject_other constructed.heap stack allsources (.array []) (Ne.symm rootDifferent)
  have nodeSame : (0 : Int) = node := by simpa [readSubscript,tupleFrame,tupleTyped] using nodeRead
  have preSame : Value.none = pre := by simpa [readSubscript,tupleFrame,tupleTyped] using preRead
  exact ⟨nodeSame.symm,preSame.symm,by simp [replaceObject],rootFrame.trans constructedContents⟩


theorem sourceRebuildSetupSeed_whileFirstRoot {before controls constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int} {finalTime : Int}
    (live : StorageLive before)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
      1 constructed finalTime after) :
    ∃ (popped : Heap) (prepared iterated : OwnedHeap) (cursor : Value) (address : Nat) (nextTime : Int),
      SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 1 .none
        ⟨popped,constructed.owners⟩ cursor 2 prepared ∧
      cursor = .reference address ∧
      prepared.heap address = some (.array [.reference allsources,.integer 0]) ∧
      prepared.heap allsources = some (.array
        (sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer)) ∧
      SourceRebuildScanRun layout.tree layout.successors intervals reverse graph stack visited none
        0 2 cursor 0 prepared nextTime iterated ∧
      SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
        nextTime iterated finalTime after := by
  cases loop with
  | done guard =>
    obtain ⟨tuple,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
    simp [sourceArrayLength,stackTyped] at guard
  | step length notEmpty pop nodeRead preRead prepare scan tail =>
    obtain ⟨nodeZero,preNone,stackEmpty,contents⟩ :=
      sourceRebuildSetupSeed_firstPopRoot live sourceTyped dictionaryTyped setup seed pop nodeRead preRead
    subst_vars
    obtain ⟨clock,address,receiver,cursorTyped,rootTyped⟩ := sourceRebuildRootPrepare_realCursor contents prepare
    have clockTwo := clock
    change _ = (2 : Int) at clockTwo
    subst_vars
    exact ⟨_,_,_,_,address,_,prepare,rfl,cursorTyped,rootTyped,scan,tail⟩

end LNF.Reducible.DfsD3
