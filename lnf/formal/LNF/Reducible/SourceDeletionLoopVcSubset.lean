module

public import LNF.Reducible.SourceDeletionPhaseVcSubset

public section

/-! Complete finite actual deletion loops preserve vc's source-generated
    real-node domain. Termination and semantic control/clock/Jungle are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDeletionBody_vcSubset {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time : Int}
    {frames : List Nat} {result : DeletionStepResult} (different : vc ≠ visited)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    DeletionVcSubset before.heap after.heap vc := by
  cases run with
  | yield frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    exact deletionVcSubset_trans (sourceDeletionEntry_vcSubset different entry)
      (deletionVcSubset_ofFrame (setObjectFrame_trans (sourceDeletionPending_setFrame childReturn)
        (setObjectFrame_trans (sourceDeletionNext_setFrame next) (sourceDeletionCandidate_setFrame candidate))))
  | exhausted frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    exact deletionVcSubset_trans (sourceDeletionEntry_vcSubset different entry)
      (deletionVcSubset_ofFrame (setObjectFrame_trans (sourceDeletionPending_setFrame childReturn)
        (setObjectFrame_trans (sourceDeletionNext_setFrame next) (sourceDeletionFinish_setFrame finish))))

theorem sourceDeletionWhile_vcSubset {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time finalTime : Int}
    {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int} (different : vc ≠ visited)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : DeletionVcSubset before.heap after.heap vc := by
  induction run with
  | empty => exact deletionVcSubset_ofFrame (fun _ _ _ => rfl)
  | resume body tail ih => exact deletionVcSubset_trans (sourceDeletionBody_vcSubset different body) ih
  | returned body => exact sourceDeletionBody_vcSubset different body

theorem sourceDeletionHybrid_vcSubset {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target node time finalTime : Int}
    {trigger root finalTrigger finalRoot : Option Int} (different : vc ≠ visited)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : DeletionVcSubset before.heap after.heap vc := by
  cases run with
  | call start loop => exact deletionVcSubset_trans (deletionVcSubset_ofFrame (sourceDeletionInitialStack_setFrame start)) (sourceDeletionWhile_vcSubset different loop)

theorem sourceDeletionOuterWhile_vcSubset {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    (different : vc ≠ visited)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) :
    DeletionVcSubset before.heap after.heap vc := by
  induction run with
  | done => exact deletionVcSubset_ofFrame (fun _ _ _ => rfl)
  | step lengthRead positive hybrid tail ih => exact deletionVcSubset_trans (sourceDeletionHybrid_vcSubset different hybrid) ih

theorem sourceDeletionOuterWhile_realContents {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    {label : N → Int} {virtualRoot : N} {nodes : List N}
    (vcOwned : before.owners vc = some (.privateStorage 24))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (typed : before.heap vc = some (.set (encodeNodes label nodes))) (real : ∀ node ∈ nodes, node ≠ virtualRoot)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) :
    ∃ next : List N, after.heap vc = some (.set (encodeNodes label next)) ∧
      (∀ node ∈ next, node ≠ virtualRoot) ∧ ∀ node ∈ next, label node ∈ nodes.map label := by
  have different : vc ≠ visited := storage_roles_separate before.owners _ _ _ _ vcOwned visitedOwned (by decide)
  exact deletionVcSubset_realContents typed real (sourceDeletionOuterWhile_vcSubset different run)

theorem sourceDeletionSubtree_hybridRealContents {before prepared after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred ci vc visited : Nat} {virtualRoot target : N} {tree : HybridTree N}
    {source rawTarget node time finalTime : Int} {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents virtualRoot tree) (realTarget : target ≠ virtualRoot)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (subtree : SourceDeletionSubtreeRun layout.tree (layout.label target) before vc prepared)
    (hybrid : SourceDeletionHybridRun layout.tree layout.dictionary intervals reverse graph pred ci vc visited
      source rawTarget node time trigger root prepared finalTime finalTrigger finalRoot after) :
    ∃ nodes next : List N, prepared.heap vc = some (.set (encodeNodes layout.label nodes)) ∧
      after.heap vc = some (.set (encodeNodes layout.label next)) ∧
      (∀ member ∈ next, member ≠ virtualRoot) ∧ ∀ member ∈ next, layout.label member ∈ nodes.map layout.label := by
  obtain ⟨nodes,typed,real⟩ := sourceDeletionSubtree_realNodeContents storage memory realTarget subtree
  have history := sourceDeletionSubtree_history (children := layout.dictionary) (intervals := intervals) (reverse := reverse) (graph := graph) subtree
  have currentVisited := maintainedHistory_oldOwners storage history _ _ visitedOwned
  have currentVc := sourceDeletionSubtree_vcOwner storage subtree
  have different : vc ≠ visited := storage_roles_separate prepared.owners _ _ _ _ currentVc currentVisited (by decide)
  obtain ⟨next,nextTyped,nextReal,subset⟩ := deletionVcSubset_realContents typed real (sourceDeletionHybrid_vcSubset different hybrid)
  exact ⟨nodes,next,typed,nextTyped,nextReal,subset⟩

end LNF.Reducible.DfsD3
