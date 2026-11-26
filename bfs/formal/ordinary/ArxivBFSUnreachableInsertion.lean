module
public import ArxivBFSMonotonic
public import ArxivBFSInsertionGuard

@[expose] public section
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSUnreachableInsertion
open Completion Relabel ActualDistances ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem edge_same (E : α → α → Bool) (x y u v : α) (different : u≠x) :
    Dynamic.update true E x y u v=E u v := by simp [Dynamic.update,different]

theorem reach_back (E : α → α → Bool) (r x y v : α)
    (outside : ¬Reachable E r x) (reached : Reachable (Dynamic.update true E x y) r v) :
    Reachable E r v := by
  induction reached with
  | root => exact .root
  | @step u v _ edge ih =>
    have different : u≠x := by intro same; subst u; exact outside ih
    rw [edge_same E x y u v different] at edge
    exact .step ih edge

theorem walk_back (E : α → α → Bool) (r x y v : α) (k : Nat)
    (outside : ¬Reachable E r x) (walk : Metric.Walk (Dynamic.update true E x y) r v k) :
    Metric.Walk E r v k := by
  induction walk with
  | root => exact .root
  | @step u v k _ edge ih =>
    have different : u≠x := by
      intro same; subst u; exact outside (Metric.walk_reachable E r ih)
    rw [edge_same E x y u v different] at edge
    exact .step ih edge

omit [DecidableEq α] in
theorem find_same (L : List α) (A B : α → Bool)
    (agree : ∀ v∈L, A v=B v) : L.find? A=L.find? B := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have head : A v=B v := agree v (by simp)
    have tail : L.find? A=L.find? B := ih (by intro u hu; exact agree u (by simp [hu]))
    simp only [List.find?_cons,head,tail]

theorem first_same (E : α → α → Bool) (r x y : α) (order : List α)
    (outside : x∉order) :
    ParentState.first (Dynamic.update true E x y) r order=ParentState.first E r order := by
  funext v
  by_cases root : v=r
  · simp [ParentState.first,root]
  · simp only [ParentState.first,ite_eq_right root]
    apply find_same
    intro u hu
    exact edge_same E x y u v (by intro same; subst u; exact outside hu)

theorem insertion_correct (E : α → α → Bool) (r x y : α) (order : List α)
    (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (outside : x∉order) :
    ValidView (Dynamic.update true E x y) r order parent level := by
  have unreachable : ¬Reachable E r x := by intro reached; exact outside ((valid.bfs.2.2.1 x).mp reached)
  have unchanged (u : α) (hu : u∈order) (v : α) : Dynamic.update true E x y u v=E u v :=
    edge_same E x y u v (by intro same; subst u; exact outside hu)
  refine ⟨⟨valid.bfs.1,valid.bfs.2.1,?_,?_⟩,valid.root_parent,?_,valid.root_level,
    valid.sorted,valid.outside,?_⟩
  · intro v
    constructor
    · intro reached
      exact (valid.bfs.2.2.1 v).mp (reach_back E r x y v unreachable reached)
    · intro member
      exact ArxivBFSMonotonic.insertion_reach E r x y v ((valid.bfs.2.2.1 v).mpr member)
  · intro i j k hij hjk hk hit miss
    have hi : i<order.length := by omega
    rw [unchanged _ (position_mem order r i hi)] at hit miss
    obtain ⟨q,hqi,edge⟩:=valid.bfs.2.2.2 i j k hij hjk hk hit miss
    refine ⟨q,hqi,?_⟩
    rw [unchanged _ (position_mem order r q (by omega))]
    exact edge
  · intro v hv
    refine ⟨ArxivBFSMonotonic.walk_mono E _ (ArxivBFSMonotonic.insert_includes E x y) r v _
      (valid.shortest v hv).1,?_⟩
    intro k walk
    exact (valid.shortest v hv).2 k (walk_back E r x y v k unreachable walk)
  · intro v hv vr
    obtain ⟨p,hp,edge,parentEq,levelEq⟩:=valid.parents v hv vr
    exact ⟨p,hp,ArxivBFSMonotonic.insert_includes E x y p v edge,parentEq,levelEq⟩

theorem first_return_correct (E : α → α → Bool) (r x y : α) (order : List α)
    (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (earliest : parent=ParentState.first E r order)
    (state : ArxivBFSInsertionGuard.State α)
    (levels : ∀ v, state.level v=if v∈order then some (level v) else none)
    (tailMissing : state.level x=none) :
    ArxivBFSInsertionGuard.start state x y=.unchanged ∧
      ValidView (Dynamic.update true E x y) r order parent level ∧
      parent=ParentState.first (Dynamic.update true E x y) r order := by
  have outside : x∉order := by
    intro inside
    rw [levels x,ite_eq_left inside] at tailMissing
    contradiction
  refine ⟨by simp [ArxivBFSInsertionGuard.start,tailMissing],
    insertion_correct E r x y order parent level valid outside,?_⟩
  exact earliest.trans (first_same E r x y order outside).symm

end DynamicLexBFS.ArxivBFSUnreachableInsertion
