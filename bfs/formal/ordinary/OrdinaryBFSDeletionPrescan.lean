module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:26–29 and S06.deletion. Every old vertex outside the deleted
tree-edge subtree retains its path and distance. Every surviving subtree
vertex has a path whose first entry is exposed by the predecessor scan. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionPrescan
open ArxivBFSBridge OrdinaryBFSState Completion
variable {α : Type} [DecidableEq α]

inductive Below (parent : α → Option α) (top : α) : α → Prop where
  | start : Below parent top top
  | child {p v : α} : Below parent top p → parent v = some p → Below parent top v

inductive InsidePath (F : α → α → Bool) (inside : α → Prop) (start : α) : α → Prop where
  | here : inside start → InsidePath F inside start start
  | step {u v : α} : InsidePath F inside start u → F u v = true → inside v → InsidePath F inside start v

theorem root_outside (E : α → α → Bool) (r y : α) (s : State α) (valid : Valid E r s)
    (notRoot : y ≠ r) : ¬ Below s.parent y r := by
  intro h
  cases h with
  | start => exact notRoot rfl
  | child _ edge =>
    rw [valid.view.root_parent] at edge
    cases edge

theorem edge_of_parent (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s)
    (v p : α) (selected : s.parent v=some p) : E p v=true := by
  have root : v≠r := by
    intro same
    rw [same,valid.view.root_parent] at selected
    cases selected
  have mem : v∈s.order := by
    apply Classical.byContradiction
    intro missing
    rw [valid.view.outside v missing] at selected
    cases selected
  obtain ⟨q,_,arc,same,_⟩ := valid.view.parents v mem root
  have equality := Option.some.inj (same.symm.trans selected)
  exact equality ▸ arc

theorem outside_walk (E : α → α → Bool) (r x y : α) (s : State α) (valid : Valid E r s)
    (v : α) (k : Nat) (walk : ParentWalk s.parent r v k) :
    ¬ Below s.parent y v → Metric.Walk (Dynamic.update false E x y) r v k := by
  induction walk with
  | root => intro _;exact .root
  | @step u v n before edge ih =>
    intro outside
    have outsideParent : ¬ Below s.parent y u := fun m => outside (.child m edge)
    have unchanged : ¬ (u=x ∧ v=y) := by
      intro h
      apply outside
      rw [h.2]
      exact .start
    have arc := edge_of_parent E r s valid v u edge
    exact .step (ih outsideParent)
      ((ArxivBFSNonTreeDeletion.delete_edge_preserved E x y u v unchanged).trans arc)

theorem outside_shortest (E : α → α → Bool) (r x y v : α) (s : State α) (valid : Valid E r s)
    (mem : v∈s.order) (outside : ¬ Below s.parent y v) :
    Metric.Walk (Dynamic.update false E x y) r v (s.level v) ∧
      ∀ n, Metric.Walk (Dynamic.update false E x y) r v n → s.level v≤n := by
  have treePath := parent_chain E r s.order s.parent s.level valid.view v mem
  refine ⟨outside_walk E r x y s valid v (s.level v) treePath outside,?_⟩
  intro n walk
  exact (valid.view.shortest v mem).2 n
    (ArxivBFSMonotonic.walk_mono _ E (ArxivBFSMonotonic.delete_included E x y) r v n walk)

omit [DecidableEq α] in
theorem first_crossing (F : α → α → Bool) (r y v : α) (parent : α → Option α) (k : Nat)
    (walk : Metric.Walk F r v k) (root : ¬ Below parent y r) :
    Below parent y v → ∃ a b, Reachable F r a ∧ ¬ Below parent y a ∧ Below parent y b ∧ F a b=true ∧
      InsidePath F (Below parent y) b v := by
  induction walk with
  | root => intro inside; exact (root inside).elim
  | @step a b n path arc ih =>
    intro inside
    by_cases enters : Below parent y a
    · obtain ⟨u,w,reachable,outside,entry,edge,suffix⟩ := ih enters
      exact ⟨u,w,reachable,outside,entry,edge,.step suffix arc inside⟩
    · exact ⟨a,b,Metric.walk_reachable F r path,enters,inside,arc,.here inside⟩

theorem predecessor_scan_complete (E : α → α → Bool) (r x y v : α) (s : State α)
    (valid : Valid E r s) (isTree : s.parent y=some x)
    (predecessors : α → List α)
    (rows : ∀ b a,a∈predecessors b ↔ Dynamic.update false E x y a b=true)
    (inside : Below s.parent y v) (reached : Reachable (Dynamic.update false E x y) r v) :
    ∃ a b, a∈s.order ∧ ¬ Below s.parent y a ∧ Below s.parent y b ∧ a∈predecessors b ∧
      InsidePath (Dynamic.update false E x y) (Below s.parent y) b v := by
  let updated := Dynamic.update false E x y
  have notRoot : y≠r := by
    intro same
    rw [same,valid.view.root_parent] at isTree
    cases isTree
  have withLength : ∀ w, Reachable updated r w → ∃ k, Metric.Walk updated r w k := by
    intro w accessible
    induction accessible with
    | root => exact ⟨0,.root⟩
    | step _ edge ih =>
      obtain ⟨k,path⟩ := ih
      exact ⟨k+1,.step path edge⟩
  obtain ⟨k,walk⟩ := withLength v reached
  obtain ⟨a,b,accessible,outside,inSubtree,arc,suffix⟩ :=
    first_crossing updated r y v s.parent k walk (root_outside E r y s valid notRoot) inside
  exact ⟨a,b,(valid.view.bfs.2.2.1 a).mp (ArxivBFSMonotonic.deletion_reach E r x y a accessible),
    outside,inSubtree,(rows b a).mpr arc,suffix⟩

theorem root_edge_is_parent (E : α → α → Bool) (r v : α) (s : State α) (valid : Valid E r s)
    (distinct : v≠r) (arc : E r v=true) : s.parent v=some r := by
  have rooted := valid.view.bfs.1
  obtain ⟨tail,order⟩ : ∃ tail,s.order=r::tail := by
    cases view : s.order with
    | nil => rw [view] at rooted;cases rooted
    | cons u tail =>
      have head : u=r := Option.some.inj (by simpa only [view,List.head?_cons] using rooted)
      exact ⟨tail,by simp [head]⟩
  simp only [valid.earliest,ParentState.first,ite_eq_right distinct,order,List.find?_cons,arc,ite_true]

theorem admitted_candidate (E : α → α → Bool) (r x y v : α) (s : State α) (valid : Valid E r s)
    (isTree : s.parent y=some x) (predecessors : α → List α)
    (rows : ∀ b a,a∈predecessors b ↔ Dynamic.update false E x y a b=true)
    (inside : Below s.parent y v) (reached : Reachable (Dynamic.update false E x y) r v) :
    ∃ a b p, s.parent a=some p ∧ a≠b ∧ ¬ Below s.parent y a ∧ Below s.parent y b ∧
      a∈predecessors b ∧ InsidePath (Dynamic.update false E x y) (Below s.parent y) b v := by
  obtain ⟨a,b,old,outside,insideB,row,path⟩ :=
    predecessor_scan_complete E r x y v s valid isTree predecessors rows inside reached
  have notRoot : y≠r := by
    intro same
    rw [same,valid.view.root_parent] at isTree
    cases isTree
  have rootOutside := root_outside E r y s valid notRoot
  have apart : a≠b := fun eq => outside (eq.symm ▸ insideB)
  have notFromRoot : a≠r := by
    intro same
    subst a
    have distinct : b≠r := fun eq => rootOutside (eq ▸ insideB)
    have arc := (rows b r).mp row
    have selected := root_edge_is_parent E r b s valid distinct
      (ArxivBFSMonotonic.delete_included E x y r b arc)
    cases insideB with
    | start =>
      have fromRoot := Option.some.inj (isTree.symm.trans selected)
      subst x
      simp [Dynamic.update,Dynamic.changed] at arc
    | child oldPath parent =>
      have fromRoot := Option.some.inj (parent.symm.trans selected)
      exact rootOutside (fromRoot ▸ oldPath)
  obtain ⟨p,_,_,choice,_⟩ := valid.view.parents a old notFromRoot
  exact ⟨a,b,p,choice,apart,outside,insideB,row,path⟩

end DynamicLexBFS.OrdinaryBFSDeletionPrescan
