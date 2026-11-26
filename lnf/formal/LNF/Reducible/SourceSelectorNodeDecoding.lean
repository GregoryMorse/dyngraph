module

public import LNF.Reducible.SourceSelectorLabelPrimitives

public section

/-! Actual raw selector tuple/minimum labels derive from BEFORE vc and
    predecessor data. No selected node/parent certificate or oracle premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem deletionEarliestParent_decoded {heap : Heap} {layout : ChildLayout N} {root node : N}
    {intervals pred vc : Nat} {predCells : N → Nat} {predecessors : N → List N}
    {target : Int} {trigger : Option Int} {pair : Int × Int}
    (graphReads : GraphInputReads heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (rootRead : readAttribute heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (nonRoot : node ≠ root)
    (run : deletionEarliestParent heap layout.tree intervals pred vc target trigger (layout.label node) = some (some pair)) :
    ∃ parent : N, layout.label parent = pair.2 := by
  have rootValue : deletionRootInt heap layout.tree = some (layout.label root) := by simp [deletionRootInt,rootRead]
  have valuesRead : deletionSetInts heap (.reference (predCells node)) = some ((predecessors node).map layout.label) := by
    simp [deletionSetInts,graphReads.sets node nonRoot,deletionDecodeInts_encoded]
  cases scoresRead : deletionParentScores heap layout.tree intervals vc target trigger (layout.label root :: (predecessors node).map layout.label) with
  | none => simp [deletionEarliestParent,rootValue,graphReads.cellRead node nonRoot,valuesRead,scoresRead] at run
  | some scores =>
    have minimum : deletionMinimum deletionPairLE scores = some pair := by
      simpa [deletionEarliestParent,rootValue,graphReads.cellRead node nonRoot,valuesRead,scoresRead] using run
    apply deletionMinimum_property deletionPairLE (fun score => ∃ parent : N, layout.label parent = score.2) _ minimum
    apply deletionParentScores_property (fun raw => ∃ parent : N, layout.label parent = raw) _ scoresRead
    intro raw member
    rcases List.mem_cons.mp member with same | later
    · exact ⟨root,same.symm⟩
    · obtain ⟨parent,belongs,equal⟩ := List.mem_map.mp later
      exact ⟨parent,equal⟩

theorem deletionCandidateRows_decoded {heap : Heap} {layout : ChildLayout N} {root : N}
    {intervals pred vc : Nat} {predCells : N → Nat} {predecessors : N → List N}
    {target : Int} {trigger : Option Int} {nodes : List N} {rows : List DeletionSelectorCandidate}
    (graphReads : GraphInputReads heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (rootRead : readAttribute heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (real : ∀ node ∈ nodes, node ≠ root)
    (run : deletionCandidateRows heap layout.tree intervals pred vc target trigger (nodes.map layout.label) = some rows) :
    ∀ candidate ∈ rows, ∃ node parent : N, node ∈ nodes ∧ layout.label node = candidate.trigger ∧ layout.label parent = candidate.parent := by
  induction nodes generalizing rows with
  | nil => simp [deletionCandidateRows] at run; subst rows; simp
  | cons node rest ih =>
    have restReal : ∀ current ∈ rest, current ≠ root := fun current member => real current (List.mem_cons_of_mem node member)
    cases parentRead : deletionEarliestParent heap layout.tree intervals pred vc target trigger (layout.label node) with
    | none => simp [deletionCandidateRows,parentRead] at run
    | some parent =>
      cases preRead : deletionSlotInt heap intervals (layout.label node) 0 with
      | none => simp [deletionCandidateRows,parentRead,preRead] at run
      | some pre =>
        cases tailRead : deletionCandidateRows heap layout.tree intervals pred vc target trigger (rest.map layout.label) with
        | none => simp [deletionCandidateRows,parentRead,preRead,tailRead] at run
        | some tail =>
          have next := ih restReal tailRead
          cases parent with
          | none =>
            have equal : tail = rows := by simpa [deletionCandidateRows,parentRead,preRead,tailRead] using run
            subst rows
            intro candidate member
            obtain ⟨current,parent,currentMember,currentLabel,parentLabel⟩ := next candidate member
            exact ⟨current,parent,List.mem_cons_of_mem node currentMember,currentLabel,parentLabel⟩
          | some pair =>
            obtain ⟨parent,parentLabel⟩ := deletionEarliestParent_decoded graphReads rootRead (real node (by simp)) parentRead
            have equal : ⟨pair.1,pair.2,pre,layout.label node⟩ :: tail = rows := by simpa [deletionCandidateRows,parentRead,preRead,tailRead] using run
            subst rows
            intro candidate member
            rcases List.mem_cons.mp member with same | later
            · subst candidate
              exact ⟨node,parent,by simp,rfl,parentLabel⟩
            · obtain ⟨current,parent,currentMember,currentLabel,parentLabel⟩ := next candidate later
              exact ⟨current,parent,List.mem_cons_of_mem node currentMember,currentLabel,parentLabel⟩

theorem deletionLocateCandidate_decoded {heap : Heap} {layout : ChildLayout N} {root : N}
    {intervals pred vc : Nat} {predCells : N → Nat} {predecessors : N → List N}
    {target : Int} {trigger : Option Int} {nodes : List N} {selected : DeletionSelectorCandidate}
    (graphReads : GraphInputReads heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (rootRead : readAttribute heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (vcTyped : heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : deletionLocateCandidate heap layout.tree intervals pred vc target trigger = some selected) :
    ∃ node parent : N, node ∈ nodes ∧ layout.label node = selected.trigger ∧ layout.label parent = selected.parent := by
  have valuesRead : deletionSetInts heap (.reference vc) = some (nodes.map layout.label) := by
    simp [deletionSetInts,vcTyped,deletionDecodeInts_encoded]
  cases rowsRead : deletionCandidateRows heap layout.tree intervals pred vc target trigger (nodes.map layout.label) with
  | none => simp [deletionLocateCandidate,valuesRead,rowsRead] at run
  | some rows =>
    have minimum : deletionMinimum deletionCandidateLE rows = some selected := by simpa [deletionLocateCandidate,valuesRead,rowsRead] using run
    exact deletionMinimum_property deletionCandidateLE _ (deletionCandidateRows_decoded graphReads rootRead real rowsRead) minimum

end LNF.Reducible.DfsD3
