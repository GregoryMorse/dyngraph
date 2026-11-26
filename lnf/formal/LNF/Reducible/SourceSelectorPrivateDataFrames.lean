module

public import LNF.Reducible.SourceSelectorHierarchyComposition

public section

/-! Actual private attribute stores preserve BEFORE vc/set and predecessor
    dictionary/set contents by object-kind separation, not future certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem stringKeyWrite_setObjectFrame {heap after : Heap} {frame address : Nat} {name : String} {value : Value} {values : List Value}
    (typed : heap address = some (.set values))
    (run : stringKeyWrite heap (.reference frame) name value = some after) : after address = heap address := by
  obtain ⟨fields,order,written⟩ := stringKeyWrite_beforeType run
  have different : address ≠ frame := by intro same; rw [same,written] at typed; cases typed
  exact stringKeyWrite_other written run different

theorem stringKeyWrite_dictionaryObjectFrame {heap after : Heap} {frame address : Nat} {name : String} {value : Value}
    {entries : Int → Option Value} {keys : List Int}
    (typed : heap address = some (.dictionary entries keys))
    (run : stringKeyWrite heap (.reference frame) name value = some after) : after address = heap address := by
  obtain ⟨fields,order,written⟩ := stringKeyWrite_beforeType run
  have different : address ≠ frame := by intro same; rw [same,written] at typed; cases typed
  exact stringKeyWrite_other written run different

theorem graphInputReads_stringKeyWrite {heap after : Heap} {frame : Nat} {name : String} {value : Value}
    {layout : GraphSourceLayout N} {root : N} {predecessors : N → List N}
    (reads : GraphInputReads heap layout root predecessors)
    (run : stringKeyWrite heap (.reference frame) name value = some after) : GraphInputReads after layout root predecessors := by
  obtain ⟨entries,keys,typed⟩ := reads.dictionary
  have dictionaryFrame := stringKeyWrite_dictionaryObjectFrame typed run
  refine ⟨⟨entries,keys,dictionaryFrame.trans typed⟩,?_,?_,reads.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript,dictionaryFrame] using reads.cellRead node nonRoot
  · intro node nonRoot
    exact (stringKeyWrite_setObjectFrame (reads.sets node nonRoot) run).trans (reads.sets node nonRoot)

end LNF.Reducible.DfsD3
