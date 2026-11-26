module
public import ArxivBFSNonTreeDeletion
public import ArxivBFSUnchangedInsertion
public import PositionStore
public import LevelEndpointSpec

@[expose] public section

set_option autoImplicit false

/-! BFS:14, BFS:18, BFS:19 and BFS:20. The appendix state exposes the
tree, both directions of the explicit numbering, and complete level ends.
The shared shortest-walk and earliest-predecessor facts justify the joint
invariant, including the parent-index ordering within each level. -/
namespace DynamicLexBFS.OrdinaryBFSState
open ArxivBFSBridge Completion Relabel
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  order : List α
  parent : α → Option α
  level : α → Nat
  children : α → List α
  index : α → Option Nat
  ends : Nat → Option Nat

structure Valid (E : α → α → Bool) (r : α) (s : State α) : Prop where
  view : ValidView E r s.order s.parent s.level
  earliest : s.parent = ParentState.first E r s.order
  childLists : ∀ p, s.children p = s.order.filter (fun v => decide (s.parent v = some p))
  index : PrefixVisited.Positions s.index s.order
  ends : ∀ k, s.ends k = LevelEnds.endpoint (s.order.map s.level) k

def materialize (order : List α) (parent : α → Option α) (level : α → Nat) : State α :=
  ⟨order,parent,level,fun p => order.filter (fun v => decide (parent v=some p)),
    (PositionStore.create order).1,LevelEnds.endpoint (order.map level)⟩

theorem materialize_valid (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (view : ValidView E r order parent level)
    (first : parent = ParentState.first E r order) :
    Valid E r (materialize order parent level) :=
  ⟨view,first,fun _ => rfl,(PositionStore.create_correct_cost order view.bfs.2.1).1,fun _ => rfl⟩

theorem initial_view (E : α → α → Bool) (r : α) (V : List α) (closed : Closed E V) (hr : r∈V) (unique : V.Nodup) :
    let order := search E r V
    ∃ levels, Valid E r (materialize order (ParentState.first E r order) levels) := by
  obtain ⟨levels,view⟩ := static_view E r V closed hr unique
  exact ⟨levels,materialize_valid E r _ _ levels view rfl⟩

theorem at_index (order : List α) (r v : α) (hv : v ∈ order) :
    position order r (order.idxOf v) = v := by
  rw [position_eq order r (order.idxOf v) (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf _

theorem inverse (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s) :
    (∀ v i, s.index v = some i → 0<i ∧ i≤s.order.length ∧ position s.order r (i-1)=v) ∧
    (∀ j, j<s.order.length → s.index (position s.order r j) = some (j+1)) := by
  refine ⟨?_,?_⟩
  · intro v i indexed
    by_cases hv : v ∈ s.order
    · have hi : i = s.order.idxOf v+1 :=
        Option.some.inj (indexed.symm.trans (by rw [valid.index v,ite_eq_left hv]))
      subst i
      have bound := List.idxOf_lt_length_of_mem hv
      exact ⟨by omega,by omega,by rw [Nat.add_sub_cancel];exact at_index s.order r v hv⟩
    · rw [valid.index v,ite_eq_right hv] at indexed
      cases indexed
  · intro j bound
    have mem := position_mem s.order r j bound
    have indexEq := ActualDistances.position_index s.order r valid.view.bfs.2.1 j bound
    rw [valid.index _,ite_eq_left mem,indexEq]

theorem level_end (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s)
    (level i : Nat) (endpoint : s.ends level=some i) :
    0<i ∧ i≤s.order.length ∧ s.level (position s.order r (i-1))=level ∧
      ∀ j,j<s.order.length → (s.level (position s.order r j)≤level ↔ j<i) := by
  let labels := s.order.map s.level
  have count : labels.length=s.order.length := List.length_map s.level
  have agrees (j : Nat) (hj : j<s.order.length) :
      position labels 0 j=s.level (position s.order r j) := by
    rw [position_eq labels 0 j (by rw [count];exact hj),position_eq s.order r j hj,List.getElem_map]
  have sorted : labels.Pairwise (fun a b => a≤b) := by
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk before
    have jOrder : j<s.order.length := count ▸ hj
    have kOrder : k<s.order.length := count ▸ hk
    have value := valid.view.sorted j k (Nat.le_of_lt before) kOrder
    rw [←agrees j jOrder,←agrees k kOrder,position_eq labels 0 j hj,position_eq labels 0 k hk] at value
    exact value
  obtain ⟨positive,within,last,threshold⟩ := LevelEndpointSpec.endpoint_position labels sorted level i
    ((valid.ends level).symm.trans endpoint)
  have withinOrder : i≤s.order.length := count ▸ within
  refine ⟨positive,withinOrder,?_,?_⟩
  · rw [←agrees (i-1) (by omega)]
    exact last
  · intro j hj
    rw [←agrees j hj]
    exact threshold j (by rw [count];exact hj)

theorem earlier_parent (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s)
    (u p : α) (hu : u ∈ s.order) (notRoot : u ≠ r) (chosen : s.parent u = some p) :
    p ∈ s.order ∧ s.order.idxOf p < s.order.idxOf u := by
  obtain ⟨q,hq,_,same,levels⟩ := valid.view.parents u hu notRoot
  have eq := Option.some.inj (same.symm.trans chosen)
  subst q
  refine ⟨hq,?_⟩
  apply Classical.byContradiction
  intro bound
  have ordered := valid.view.sorted (s.order.idxOf u) (s.order.idxOf p) (by omega)
    (List.idxOf_lt_length_of_mem hq)
  rw [at_index s.order r u hu,at_index s.order r p hq] at ordered
  omega

theorem earliest_le (E : α → α → Bool) (r : α) (order : List α)
    (v p w : α) (unique : order.Nodup) (notRoot : v ≠ r)
    (chosen : ParentState.first E r order v = some p) (mem : w ∈ order) (edge : E w v = true) :
    order.idxOf p ≤ order.idxOf w := by
  have found : order.find? (fun q => E q v) = some p := by
    simpa only [ParentState.first,ite_eq_right notRoot] using chosen
  apply Classical.byContradiction
  intro bound
  have wi := List.idxOf_lt_length_of_mem mem
  have before : w ∈ order.take (order.idxOf p) := by
    exact List.mem_take_iff_getElem.mpr ⟨order.idxOf w,by omega,List.getElem_idxOf _⟩
  cases scan : (order.take (order.idxOf p)).find? (fun q => E q v) with
  | none => exact (by simpa [edge] using (List.find?_eq_none.mp scan) w before)
  | some q =>
    have selected := ArxivBFSNonTreeDeletion.find_prefix order (fun q => E q v) (order.idxOf p) q scan
    have same := Option.some.inj (selected.symm.trans found)
    subst q
    obtain ⟨j,hj,hp⟩ := List.mem_take_iff_getElem.mp (List.mem_of_find?_eq_some scan)
    have ji : j < order.length := by omega
    have equal : position order r j = p := (position_eq order r j ji).trans hp
    have pBefore := ActualDistances.position_index order r unique j ji
    rw [equal] at pBefore
    omega

theorem parent_order (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s)
    (u v p q : α) (hu : u ∈ s.order) (hv : v ∈ s.order) (ur : u ≠ r)
    (vr : v ≠ r) (up : s.parent u = some p) (vq : s.parent v = some q)
    (order : s.order.idxOf u < s.order.idxOf v) :
    s.order.idxOf p ≤ s.order.idxOf q := by
  have pp := earlier_parent E r s valid u p hu ur up
  have pq := earlier_parent E r s valid v q hv vr vq
  have firstU : ParentState.first E r s.order u = some p := valid.earliest ▸ up
  have firstV : ParentState.first E r s.order v = some q := valid.earliest ▸ vq
  apply Classical.byContradiction
  intro wrong
  have noEdge : E q u = false := by
    cases h : E q u with
    | false => rfl
    | true => have hle := earliest_le E r s.order u p q valid.view.bfs.2.1 ur firstU pq.1 h;omega
  have edge := (first_edges E r v q s.order firstV).2
  have iq : position s.order r (s.order.idxOf q) = q := at_index s.order r q pq.1
  have iu : position s.order r (s.order.idxOf u) = u := at_index s.order r u hu
  have iv : position s.order r (s.order.idxOf v) = v := at_index s.order r v hv
  obtain ⟨j,earlier,witness⟩ := valid.view.bfs.2.2.2 (s.order.idxOf q) (s.order.idxOf u) (s.order.idxOf v)
    (by have h := pp.2;omega) order (List.idxOf_lt_length_of_mem hv)
    (by rw [iq,iv];exact edge) (by rw [iq,iu];exact noEdge)
  rw [iu] at witness
  have hj : j<s.order.length := by have h := List.idxOf_lt_length_of_mem hv;have h' := pp.2;omega
  have member := position_mem s.order r j hj
  have eq := ActualDistances.position_index s.order r valid.view.bfs.2.1 j hj
  have hle := earliest_le E r s.order u p _ valid.view.bfs.2.1 ur firstU member witness
  omega

theorem delete_non_tree (E : α → α → Bool) (r x y : α) (s : State α) (valid : Valid E r s)
    (guard : s.parent y ≠ some x) : Valid (Dynamic.update false E x y) r s := by
  obtain ⟨view,earliest⟩ := ArxivBFSNonTreeDeletion.delete_nontree_correct E r x y s.order s.parent s.level
    valid.view valid.earliest guard
  exact ⟨view,earliest,valid.childLists,valid.index,valid.ends⟩

def guardState (s : State α) : ArxivBFSInsertionGuard.State α :=
  ⟨fun v => if v∈s.order then some (s.level v) else none,s.parent,
    fun v => (s.index v).map (· - 1)⟩

theorem insert_unchanged (E : α → α → Bool) (r x y : α) (s : State α) (valid : Valid E r s)
    (guard : ArxivBFSInsertionGuard.start (guardState s) x y = .unchanged) :
    Valid (Dynamic.update true E x y) r s := by
  have indices : ∀ v ∈ s.order,(guardState s).index v=some (s.order.idxOf v) := by
    intro v mem
    simp only [guardState,valid.index v,ite_eq_left mem,Option.map_some,Nat.add_sub_cancel]
  obtain ⟨view,earliest⟩ := ArxivBFSUnchangedInsertion.unchanged_correct E r x y s.order s.parent s.level
    valid.view valid.earliest (guardState s) (fun _ => rfl) rfl indices guard
  exact ⟨view,earliest,valid.childLists,valid.index,valid.ends⟩

end DynamicLexBFS.OrdinaryBFSState
