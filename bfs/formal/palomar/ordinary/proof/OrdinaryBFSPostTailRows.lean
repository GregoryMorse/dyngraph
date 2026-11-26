module
public import OrdinaryBFSFirstLayerCut
public import VirtualOrderedReparent

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. The tail dispatch changes just the two real rows touched
by relocation. The former owner can be later in the same parent layer
when the head has equal distance, so the remainder uses the new counts. -/
namespace DynamicLexBFS.OrdinaryBFSPostTailRows
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSInitialParent
open OrdinaryBFSParentLoop OrdinaryBFSParentEntry OrdinaryBFSPreTailLoop
open OrdinaryBFSInsertionWindow OrdinaryBFSLiveParent OrdinaryBFSPostTail
open OwnedChildOrder VirtualOrderedEdges VirtualOrderedReparent
variable {α : Type} [DecidableEq α]

def afterRows (old : State α) (x y p : α) : List α :=
  if p = x then old.children p ++ [y]
  else if old.parent y = some p then (old.children p).erase y else old.children p

def afterSizes (sizes : α → Nat) (x : α) (previous : Option α) (p : α) : Nat :=
  if p = x then sizes p + 1 else if previous = some p then sizes p - 1 else sizes p

theorem old_owner (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (previous : old.parent y = some p) : y ∈ old.children p ∧
      (old.level x < old.level p ∨ (old.level x = old.level p ∧ old.order.idxOf x < old.order.idxOf p)) := by
  have seen : y ∈ old.order := by
    by_cases seen : y ∈ old.order
    · exact seen
    · rw [h.view.outside y seen] at previous
      cases previous
  have row : y ∈ old.children p := by
    rw [h.childLists p]
    exact List.mem_filter.mpr ⟨seen,decide_eq_true previous⟩
  have parentDepth := (child_depth E r old h p y row).2.2
  obtain ⟨tail,targetDepth,minDepth⟩ := active_bounds old x y target begins
  have deeper := minDepth seen
  refine ⟨row,?_⟩
  by_cases strict : old.level x < old.level p
  · exact Or.inl strict
  · have level : old.level x = old.level p := by omega
    have yLevel : (guardState old).level y = some (old.level x+1) := by
      have depth : old.level y = old.level x+1 := by omega
      simp [guardState,seen,depth]
    have xLevel : (guardState old).level x = some (old.level x) := by simp [guardState,tail]
    have yOther : y ≠ r := by intro eq; rw [eq,h.view.root_parent] at previous; cases previous
    have parentMem := (earlier_parent E r old h y p seen yOther previous).1
    have xIndex : (guardState old).index x = some (old.order.idxOf x) := by simp [guardState,h.index x,tail]
    have pIndex : (guardState old).index p = some (old.order.idxOf p) := by simp [guardState,h.index p,parentMem]
    have parent : (guardState old).parent y = some p := previous
    refine Or.inr ⟨level,?_⟩
    apply Nat.lt_of_not_ge
    intro noEarlier
    simp [ArxivBFSInsertionGuard.start,xLevel,yLevel,parent,xIndex,pIndex,Nat.not_lt.mpr noEarlier] at begins

theorem read_rows (r : α) (old : State α) (s : VirtualTree.State α) (rel : Linked r old s) :
    ∃ rows, Represented s rows ∧ rows.real r = old.children := by
  obtain ⟨direct,dr,_⟩ := rel.model.children
  obtain ⟨rootIndex,rr,_⟩ := rel.model.roots
  refine ⟨⟨direct,rootIndex⟩,⟨dr,rr⟩,?_⟩
  funext p
  have physical := rel.rows p
  by_cases root : p = r
  · simp only [ChildRow,ite_eq_left root] at physical
    obtain ⟨other,rep,_,eq⟩ := physical
    simpa only [Rows.real,ite_eq_left root,rows_unique s.roots rootIndex other rr rep] using eq
  · simp only [ChildRow,ite_eq_right root] at physical
    obtain ⟨other,rep,_,eq⟩ := physical
    simpa only [Rows.real,ite_eq_right root,rows_unique s.children direct other dr rep] using eq

theorem write_rows (r : α) (s : VirtualTree.State α) (model : VirtualTree.Model r s)
    (rows : Rows α) (rep : Represented s rows) (p : α) : ChildRow r s p (rows.real r p) := by
  by_cases root : p = r
  · simp only [ChildRow,Rows.real,ite_eq_left root]
    exact ⟨rows.rootIndex,rep.rootIndex,owners s.roots _ _ rep.rootIndex model.roots,rfl⟩
  · simp only [ChildRow,Rows.real,ite_eq_right root]
    exact ⟨rows.direct,rep.direct,owners s.children _ _ rep.direct model.children,rfl⟩

theorem row_formula (old : State α) (x y : α) (different : old.parent y ≠ some x) :
    appendAt (removePrevious old.children (old.parent y) y) x y = afterRows old x y := by
  funext p
  cases previous : old.parent y with
  | none => by_cases tail : p = x <;> simp [afterRows,previous,removePrevious,appendAt,OwnedChildLists.writeRow,tail]
  | some q =>
    have away : x ≠ q := by intro eq; subst q; exact different previous
    by_cases tail : p = x
    · simp [afterRows,removePrevious,appendAt,eraseAt,OwnedChildLists.writeRow,tail,away]
    · by_cases owner : p = q
      · subst p
        simp [afterRows,previous,removePrevious,appendAt,eraseAt,OwnedChildLists.writeRow,tail]
      · simp [afterRows,previous,removePrevious,appendAt,eraseAt,OwnedChildLists.writeRow,tail,owner,Ne.symm owner]

theorem edit_rows (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (tree : VirtualTree.State α) (rel : Linked r old tree) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (out : VirtualTree.State α)
    (edited : out = (OrdinaryBFSChildEdit.edit r tree x y target true false).1)
    (model : VirtualTree.Model r out) : ∀ p, ChildRow r out p (afterRows old x y p) := by
  have reparent := head_reparents E r old tree h rel x y target w begins read
  have parentEq := congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree h rel)
  change VirtualTree.parent r tree y = old.parent y at parentEq
  have different : old.parent y ≠ some x := by
    intro previous
    rcases (old_owner E r old h x y x target begins previous).2 with depth | ⟨_,rank⟩ <;> omega
  obtain ⟨rows,represented,shape⟩ := read_rows r old tree rel
  obtain ⟨next,representedNext,shapeNext⟩ := reparent_rows r tree rows x y rel.model represented
    (head_nonroot E r old tree h rel x y target begins)
  rw [shape,parentEq,row_formula old x y different] at shapeNext
  rw [edited,reparent] at model ⊢
  intro p
  rw [←shapeNext]
  exact write_rows r _ model next representedNext p

theorem size_formula (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (sizes : α → Nat) (counts : ∀ q, sizes q = (old.children q).length) :
    afterSizes sizes x (old.parent y) p = (afterRows old x y p).length := by
  by_cases tail : p = x
  · simp [afterSizes,afterRows,tail,counts]
  · by_cases removed : old.parent y = some p
    · have member := (old_owner E r old h x y p target begins removed).1
      simp [afterSizes,afterRows,tail,removed,counts,List.length_erase_of_mem member]
    · simp [afterSizes,afterRows,tail,removed,counts]

theorem later_row (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p : α) (different : p ≠ x) :
    afterRows old x y p = (old.children p).filter (fun v => decide (v ≠ y)) := by
  have unique : (old.children p).Nodup := by rw [h.childLists]; exact h.view.bfs.2.1.filter _
  have exactErase : (old.children p).erase y = (old.children p).filter (fun v => decide (v ≠ y)) := by
    rw [unique.erase_eq_filter] <;> congr 1
  by_cases previous : old.parent y = some p
  · simp [afterRows,different,previous,exactErase]
  · have absent : y ∉ old.children p := fun mem => previous (child_depth E r old h p y mem).2.1
    have same := List.erase_eq_self_iff.mpr absent
    rw [←exactErase,same]
    simp only [afterRows,ite_eq_right different,ite_eq_right previous]

theorem run_with_rows (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    let start := startBody old tree w.write x y
    let i := w.first-1
    let fuel := old.order.idxOf x-i
    ∃ lead moved done, runRange succ r (old.level x) sizes fuel i start = some lead ∧
      runLiveParent succ r x target lead.body.state (sizes x) = some moved ∧
      AfterTail E r old x y target w.write done moved.body.state ∧
      TailFrame r old tree x y target w.write lead.body.state moved.body.state ∧
      (∀ p, ChildRow r moved.body.state.tree p (afterRows old x y p)) ∧
      (∀ p, afterSizes sizes x (old.parent y) p = (afterRows old x y p).length) := by
  obtain ⟨lead,moved,done,ran,_,emitted,post,_,frame,_⟩ :=
    run_post_tail_trace E succ r old h tree rel sizes counts x y target w begins read
  exact ⟨lead,moved,done,ran,emitted,post,frame,
    edit_rows E r old h tree rel x y target w begins read _ frame.edited post.ready.tree,
    fun p => size_formula E r old h x y p target begins sizes counts⟩

end DynamicLexBFS.OrdinaryBFSPostTailRows
