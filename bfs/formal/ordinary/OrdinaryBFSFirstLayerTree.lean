module
public import OrdinaryBFSFirstLayerParents

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. Project the initial linked representation to logical
parent and level fields. The first relocation writes precisely the
head's logical fields and leaves it without children at its new depth. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLayerTree
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSInitialParent
open OrdinaryBFSInsertionWindow OrdinaryBFSParentLoop OrdinaryBFSChildEdit
variable {α : Type} [DecidableEq α]

structure Linked (r : α) (old : State α) (tree : VirtualTree.State α) : Prop where
  model : VirtualTree.Model r tree
  levels : tree.level = (guardState old).level
  rows : ∀ p, ChildRow r tree p (old.children p)

def oldFields (old : State α) : AuxFields.State α := ⟨old.parent,(guardState old).level⟩

theorem linked_presence (r : α) (old : State α) (tree : VirtualTree.State α)
    (rel : Linked r old tree) (v : α) : tree.present v = true ↔ v ∈ old.order := by
  rw [←rel.model.level_present v,rel.levels]
  by_cases member : v ∈ old.order <;> simp [guardState,member]

theorem row_parent (r : α) (tree : VirtualTree.State α) (h : VirtualTree.Model r tree)
    (p v : α) (row : List α) (real : ChildRow r tree p row) :
    v ∈ row ↔ VirtualTree.parent r tree v = some p := by
  by_cases root : p = r
  · subst p
    simp only [ChildRow,ite_true] at real
    obtain ⟨rows,_,owners,listed⟩ := real
    rw [←listed,owners r v,VirtualTree.raw_root r tree h v]
    cases recorded : tree.rootEdge v <;> simp [VirtualTree.rootParents,recorded]
  · simp only [ChildRow,ite_eq_right root] at real
    obtain ⟨rows,_,owners,listed⟩ := real
    rw [←listed,owners p v,VirtualTree.raw_nonroot r tree v p root]

theorem linked_fields (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (valid : Valid E r old) (rel : Linked r old tree) : VirtualTree.fields r tree = oldFields old := by
  apply VirtualLevels.fields_ext
  · funext v
    have agree (p : α) : VirtualTree.parent r tree v = some p ↔ old.parent v = some p := by
      rw [←row_parent r tree rel.model p v _ (rel.rows p),valid.childLists p]
      simp only [List.mem_filter,decide_eq_true_eq]
      refine ⟨And.right,fun actual => ⟨?_,actual⟩⟩
      by_cases mem : v ∈ old.order
      · exact mem
      · rw [valid.view.outside v mem] at actual
        cases actual
    change VirtualTree.parent r tree v = old.parent v
    cases left : VirtualTree.parent r tree v with
    | none =>
      cases right : old.parent v with
      | none => rfl
      | some p =>
        have impossible := (agree p).mpr right
        rw [left] at impossible
        cases impossible
    | some p => exact ((agree p).mp left).symm
  · exact rel.levels

theorem head_nonroot (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (h : Valid E r old) (rel : Linked r old tree) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) : y ≠ r := by
  intro eq
  subst y
  have reached := (linked_presence r old tree rel r).mp rel.model.root_present
  obtain ⟨_,successor,minimum⟩ := active_bounds old x r target begins
  have depth := minimum reached
  rw [h.view.root_level] at depth
  omega

theorem head_reparents (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (h : Valid E r old) (rel : Linked r old tree) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    edit r tree x y target true false = VirtualReparent.reparent r tree x y := by
  have oldDistinct := (List.nodup_append.mp (initially_distinct E r old h x y target w begins read)).2.1
  have notChild : y ∉ old.children x := fun mem => (List.nodup_append.mp oldDistinct).2.2 y mem y (by simp) rfl
  have move : tree.parent y ≠ some x ∨ tree.parent y = some r := by
    by_cases same : tree.parent y = some x
    · by_cases root : x = r
      · exact Or.inr (root ▸ same)
      · have normalized := (VirtualTree.raw_nonroot r tree y x root).mpr same
        exact False.elim (notChild ((row_parent r tree rel.model x y _ (rel.rows x)).mpr normalized))
    · exact Or.inl same
  simp only [edit,Bool.false_eq_true,ite_false,true_and,ite_eq_left move]

theorem head_edit (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (h : Valid E r old) (rel : Linked r old tree) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    VirtualTree.fields r (edit r tree x y target true false).1 =
      AuxFields.put (oldFields old) y (some x) (some target) := by
  obtain ⟨xMem,targetEq,yLower⟩ := active_bounds old x y target begins
  have different : x ≠ y := by intro eq; subst y; have dy := yLower xMem; omega
  have level : tree.level x = some (old.level x) := by simp [rel.levels,guardState,xMem]
  have mapped := (VirtualReparent.reparent_correct_cost r tree x y rel.model
    (head_nonroot E r old tree h rel x y target begins) different
    ((linked_presence r old tree rel x).mpr xMem)).2.1
  have successor : (tree.level x).getD 0+1 = target := by simp [level,targetEq]
  rw [head_reparents E r old tree h rel x y target w begins read]
  simpa only [successor,linked_fields E r old tree h rel] using mapped

theorem no_child_of_head_at_target (E : α → α → Bool) (r : α) (old : State α)
    (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (after : VirtualTree.State α) (writes : VirtualTree.fields r after = AuxFields.put (oldFields old) y (some x) (some target)) :
    ∀ v, after.level v = some target → after.parent v ≠ some y := by
  obtain ⟨xMem,targetEq,yLower⟩ := active_bounds old x y target begins
  have different : x ≠ y := by intro eq; subst y; have dy := yLower xMem; omega
  have yRoot := head_nonroot E r old tree h rel x y target begins
  intro v same raw
  have normalized := (VirtualTree.raw_nonroot r after v y yRoot).mpr raw
  have parentEq := congrArg (fun f : AuxFields.State α => f.parent v) writes
  have levelEq := congrArg (fun f : AuxFields.State α => f.level v) writes
  by_cases head : v = y
  · subst v
    simp [VirtualTree.fields,AuxFields.put,normalized,Ne.symm different] at parentEq
  · have owner : old.parent v = some y := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,head,normalized] using parentEq.symm
    have depth : (guardState old).level v = some target := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,head,same] using levelEq.symm
    have seen : v ∈ old.order := by by_cases mem : v ∈ old.order <;> simp [guardState,mem] at depth ⊢
    have oldDepth : old.level v = target := by simpa [guardState,seen] using depth
    have member : v ∈ old.children y := by rw [h.childLists y]; exact List.mem_filter.mpr ⟨seen,decide_eq_true owner⟩
    have deeper := (child_depth E r old h y v member).2.2
    have notRoot : v ≠ r := by intro eq; rw [eq,h.view.root_parent] at owner; cases owner
    have ySeen := (earlier_parent E r old h v y seen notRoot owner).1
    have minDepth := yLower ySeen
    omega

end DynamicLexBFS.OrdinaryBFSFirstLayerTree
