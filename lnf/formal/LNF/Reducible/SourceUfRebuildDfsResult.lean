module

public import LNF.Reducible.SourceUfInitRebuildInputs

public section

/-! Actual first _rebuild statement: root-list argument evaluation, DFS return
    allocation, native triple unpack and three caller attribute assignments.
    The returned tuple address is the actual allocation witness, not an
    arbitrary array in the AFTER heap. UF sweep and counter suffix are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfRebuildDfsRun (layout : TreeConstructorLayout)
    (self graph sources allsources stack visited intervals reverse : Nat)
    (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | rebuild {arguments controls constructed looped returned treeBound intervalBound after : OwnedHeap}
      {root finalTime : Int} {tuple : Nat} {values : List Value} {treeValue intervalValue reverseValue : Value}
      (rootRead : readAttribute before.heap (.reference self) "root" = some (.integer root))
      (rootList : allocateOwned before sources (.privateStorage 8) (.array [.integer root]) = some arguments)
      (graphRead : readAttribute arguments.heap (.reference self) "succ" = some (.reference graph))
      (setup : SourceRebuildSetupRun sources graph allsources stack visited arguments controls)
      (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
      (loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited order
        1 constructed finalTime looped)
      (returnTuple : allocateOwned looped tuple (.privateStorage 14)
        (.array [.reference layout.tree,.reference intervals,.reference reverse]) = some returned)
      (unpack : SourceUfTupleUnpackRun 3 tuple returned values)
      (treeLocal : values[0]? = some treeValue)
      (intervalLocal : values[1]? = some intervalValue)
      (reverseLocal : values[2]? = some reverseValue)
      (treeWrite : ownedTreeAttributeAssign returned self "dfs_tree" treeValue = some treeBound)
      (intervalWrite : ownedTreeAttributeAssign treeBound self "dfs_int" intervalValue = some intervalBound)
      (reverseWrite : ownedTreeAttributeAssign intervalBound self "dfs_revint" reverseValue = some after) :
      SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after

private theorem inputFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse token : Nat} {order : Option Nat}
    {name : String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    readAttribute after.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  cases run with
  | @rebuild arguments controls constructed looped returned treeBound intervalBound after root finalTime tuple values treeValue intervalValue reverseValue rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    obtain ⟨attrs,attrOrder,typed⟩ := ufReadAttribute_beforeType rootRead
    have allocationFrame := allocateOwned_old_frame live owned rootList
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have dfsFrame := sourceWholeRebuild_observerAttributeFrame (allocateOwned_live live rootList)
      (graphRegistry_allocate live registry rootList) (allocationFrame.1.trans typed)
      (allocationFrame.2.trans owned) dfs
    have objectFrame := dfsFrame.1.trans allocationFrame.1
    have reads : readAttribute returned.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
      simp only [readAttribute,objectFrame]
    exact (ufAttributeAssign_namedFieldFrame nonReverse reverseWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonIntervals intervalWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonTree treeWrite).trans reads))

theorem sourceUfRebuild_dfsResultFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference layout.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) := by
  cases run with
  | @rebuild arguments controls constructed looped returned treeBound intervalBound after root finalTime tuple values treeValue intervalValue reverseValue rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have returnedTyped := (allocateOwned_new_role returnTuple).2
    cases unpack with
    | unpack read length =>
      have actualValues := Object.array.inj (Option.some.inj (read.symm.trans returnedTyped))
      subst values
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at treeLocal intervalLocal reverseLocal
      subst treeValue; subst intervalValue; subst reverseValue
      have treeField : readAttribute treeBound.heap (.reference self) "dfs_tree" = some (.reference layout.tree) := by
        rw [ufAttributeAssign_read treeWrite "dfs_tree"]; rfl
      have intervalField : readAttribute intervalBound.heap (.reference self) "dfs_int" = some (.reference intervals) := by
        rw [ufAttributeAssign_read intervalWrite "dfs_int"]; rfl
      have reverseField : readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) := by
        rw [ufAttributeAssign_read reverseWrite "dfs_revint"]; rfl
      exact ⟨(ufAttributeAssign_namedFieldFrame (by decide : "dfs_tree" ≠ "dfs_revint") reverseWrite).trans
        ((ufAttributeAssign_namedFieldFrame (by decide : "dfs_tree" ≠ "dfs_int") intervalWrite).trans treeField),
        (ufAttributeAssign_namedFieldFrame (by decide : "dfs_int" ≠ "dfs_revint") reverseWrite).trans intervalField,reverseField⟩

theorem sourceUfRebuild_dfsInputFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse token : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    readAttribute after.heap (.reference self) "root" = readAttribute before.heap (.reference self) "root" ∧
    readAttribute after.heap (.reference self) "succ" = readAttribute before.heap (.reference self) "succ" ∧
    readAttribute after.heap (.reference self) "pred" = readAttribute before.heap (.reference self) "pred" := by
  exact ⟨inputFrame live registry owned (by decide) (by decide) (by decide) run,
    inputFrame live registry owned (by decide) (by decide) (by decide) run,
    inputFrame live registry owned (by decide) (by decide) (by decide) run⟩

end LNF.Reducible.DfsD3
