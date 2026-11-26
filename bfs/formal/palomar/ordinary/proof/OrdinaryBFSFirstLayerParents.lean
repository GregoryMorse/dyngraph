module
public import OrdinaryBFSFirstLayerMetric

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. The original parent layer still supplies every possible
earliest predecessor at the first affected distance. The active guard
makes the insertion tail the earliest predecessor of the head. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLayerParents
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric Completion
open OrdinaryBFSInitialParent OrdinaryBFSPreTail
variable {α : Type} [DecidableEq α]

def Earliest (E : α → α → Bool) (order : List α) (p v : α) : Prop :=
  p ∈ order ∧ E p v = true ∧ ∀ q ∈ order, E q v = true → order.idxOf p ≤ order.idxOf q

def movedParent (old : State α) (x y v : α) : Option α := if v = y then some x else old.parent v
def movedLevel (old : State α) (y : α) (target : Nat) (v : α) : Nat := if v = y then target else old.level v

theorem no_edge_before_tail (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (q : α) (qMem : q ∈ old.order) (before : old.order.idxOf q < old.order.idxOf x) : E q y = false := by
  obtain ⟨xMem,targetEq,yLower⟩ := active_bounds old x y target begins
  cases arc : E q y with
  | false => rfl
  | true =>
    have toHead : Metric.Walk E r y (old.level q+1) := .step (h.view.shortest q qMem).1 arc
    have yMem : y ∈ old.order := (h.view.bfs.2.2.1 y).mp (Metric.walk_reachable E r toHead)
    have lower := (h.view.shortest y yMem).2 _ toHead
    have sorted := h.view.sorted (old.order.idxOf q) (old.order.idxOf x) (Nat.le_of_lt before)
      (List.idxOf_lt_length_of_mem xMem)
    rw [at_index old.order r q qMem,at_index old.order r x xMem] at sorted
    have exactLevel : old.level y = old.level x+1 := by have minimum := yLower yMem; omega
    have away : y ≠ r := by intro eq; rw [eq,h.view.root_level] at exactLevel; omega
    obtain ⟨p,pMem,_,parent,_⟩ := h.view.parents y yMem away
    have found : ParentState.first E r old.order y = some p := h.earliest ▸ parent
    have earliest := earliest_le E r old.order y p q h.view.bfs.2.1 away found qMem arc
    have xIndex : (guardState old).index x = some (old.order.idxOf x) := by simp [guardState,h.index x,xMem]
    have pIndex : (guardState old).index p = some (old.order.idxOf p) := by simp [guardState,h.index p,pMem]
    have tailLevel : (guardState old).level x = some (old.level x) := by simp [guardState,xMem]
    have headLevel : (guardState old).level y = some (old.level x+1) := by simp [guardState,yMem,exactLevel]
    have record : (guardState old).parent y = some p := parent
    have notLater : ¬old.order.idxOf x < old.order.idxOf p := by omega
    simp [ArxivBFSInsertionGuard.start,tailLevel,headLevel,record,pIndex,xIndex,notLater] at begins

theorem first_parent_head (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) :
    Earliest (Dynamic.update true E x y) old.order x y := by
  refine ⟨(active_bounds old x y target begins).1,by simp [Dynamic.update,Dynamic.changed],?_⟩
  intro q mem arc
  apply Nat.le_of_not_gt
  intro early
  have different : q ≠ x := by intro eq; rw [eq] at early; omega
  rw [ArxivBFSUnreachableInsertion.edge_same E x y q y different,
    no_edge_before_tail E r old h x y target begins q mem early] at arc
  cases arc

theorem earlier_parent_preserved (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v p : α) (different : v ≠ y) (seen : v ∈ old.order) (root : v ≠ r)
    (recorded : old.parent v = some p) : Earliest (Dynamic.update true E x y) old.order p v := by
  have oldFirst : ParentState.first E r old.order v = some p := h.earliest ▸ recorded
  have arc := (ArxivBFSBridge.first_edges E r v p old.order oldFirst).2
  refine ⟨(earlier_parent E r old h v p seen root recorded).1,
    ArxivBFSMonotonic.insert_includes E x y p v arc,?_⟩
  intro q mem step
  have unchanged : Dynamic.update true E x y q v = E q v := by
    by_cases same : q = x
    · subst q
      simp [Dynamic.update,Dynamic.changed,different]
    · exact ArxivBFSUnreachableInsertion.edge_same E x y q v same
  rw [unchanged] at step
  exact earliest_le E r old.order v p q h.view.bfs.2.1 root oldFirst mem step

theorem semantic_prefix (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (done : List α) (cut : CoveredAt old (old.level x) (old.order.idxOf x) done) :
    ∀ v ∈ done ++ (old.children x ++ [y]),
      AtDistance (Dynamic.update true E x y) r v (movedLevel old y target v) ∧
      (v ≠ r → ∃ p, movedParent old x y v = some p ∧ Earliest (Dynamic.update true E x y) old.order p v) := by
  obtain ⟨_,size,_⟩ := active_bounds old x y target begins
  intro v seen
  by_cases head : v = y
  · subst v
    refine ⟨?_,fun _ => ⟨x,by simp [movedParent],first_parent_head E r old h x y target begins⟩⟩
    simpa only [movedLevel,ite_true] using
      (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  · have original : v ∈ old.order ∧ old.level v ≤ target := by
      rcases List.mem_append.mp seen with placed | post
      · obtain ⟨mem,lo | ⟨_,_,level,_⟩⟩ := (cut v).mp placed
        · exact ⟨mem,by omega⟩
        · exact ⟨mem,by omega⟩
      · rcases List.mem_append.mp post with child | single
        · obtain ⟨mem,_,depth⟩ := child_depth E r old h x v child
          exact ⟨mem,by omega⟩
        · exact False.elim (head (by simpa using single))
    refine ⟨?_,?_⟩
    · simpa only [movedLevel,ite_eq_right head] using
        (first_distances E r old h x y target begins v (old.level v) original.2).mpr (Or.inr ⟨head,original.1,rfl⟩)
    · intro root
      obtain ⟨p,_,_,recorded,_⟩ := h.view.parents v original.1 root
      exact ⟨p,by simpa [movedParent,head] using recorded,
        earlier_parent_preserved E r old h x y v p head original.1 root recorded⟩

end DynamicLexBFS.OrdinaryBFSFirstLayerParents
