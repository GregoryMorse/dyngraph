module
public import OrdinaryBFSGraphHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Both initialized adjacency indexes have bounded support
through all actual arc registrations, including the boundary between
the forward and reverse writes. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInitializationSpace
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory
open OrdinaryBFSAdjacencyEdit OrdinaryBFSAdjacencyStorage OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSMixedStep OrdinaryBFSInitializedHistory OrdinaryBFSInitialCertificateStorage
open OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSState OrdinaryBFSQueue OrdinaryBFSQueueInvariant
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem widen_table (s : Index α) (n m budget : Nat) (cap : m ≤ budget) (fit : TableFits s n m) :
    TableFits s n budget := by
  obtain ⟨keys,pairs,links,members,slots,arcs⟩ := fit
  exact ⟨keys,pairs,links,members,by omega,by omega⟩

inductive BuildSpace (n m : Nat) : GraphIndex α → List (α × α) → Prop where
  | stop {g} : TableFits g.successor n m → TableFits g.predecessor n m → BuildSpace n m g []
  | add {g x y rest}
      (forward : TableFits g.successor n m)
      (reverse : TableFits g.predecessor n m)
      (middleForward : TableFits (writeForward true g x y).1.successor n m)
      (middleReverse : TableFits (writeForward true g x y).1.predecessor n m)
      (tail : BuildSpace n m (edit true g x y).1 rest) :
      BuildSpace n m g ((x,y)::rest)

theorem build_space (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup)
    (m : Nat) (s : GraphIndex α) (G : α → α → Bool) (stores : Exact s G)
    (arcs : List (α × α)) (room : (outgoing vertices (rowsOf s.successor)).length+arcs.length ≤ m)
    (front : TableFits s.successor vertices.length m) (back : TableFits s.predecessor vertices.length m) :
    BuildSpace vertices.length m s arcs := by
  induction arcs generalizing s G with
  | nil => exact .stop front back
  | cons pair rest ih =>
    obtain ⟨x,y⟩ := pair
    let S := rowsOf s.successor
    let P := rowsOf s.predecessor
    let after := (edit true s x y).1
    let count := (outgoing vertices S).length
    have bound : count+1 ≤ m := by change count+((x,y)::rest).length ≤ m at room; simp only [List.length_cons] at room; omega
    obtain ⟨_,_,middleForward,middleReverse,nextForward,nextReverse⟩ :=
      edit_peak true G s S P stores vertices allVertices distinct x y
    have revised := (edit_correct true G s S P stores x y).1
    have kept := exact_of_stores _ _ _ _ revised
    have row := (rows_exact _ after _ _ revised).1
    have noDuplicates := slots_nodup (fun u v => (u,v)) (editRows true S x y)
      (fun _ _ _ _ equal => Prod.mk.inj equal)
      (OwnedChildMove.row_nodup _ _ revised.forward.rows_linked) vertices distinct
    have nextCount := rows_grow_by_at_most_one true S x y vertices
      (OwnedChildMove.row_nodup _ S stores.forward.rows_linked) noDuplicates
    have tailRoom : (outgoing vertices (rowsOf after.successor)).length+rest.length ≤ m := by
      rw [row]
      change (outgoing vertices (editRows true S x y)).length ≤ count+1 at nextCount
      change count+((x,y)::rest).length ≤ m at room
      simp only [List.length_cons] at room
      omega
    exact .add front back (widen_table _ _ _ _ bound middleForward)
      (widen_table _ _ _ _ (by omega : count ≤ m) middleReverse)
      (ih after _ kept tailRoom (widen_table _ _ _ _ bound nextForward) (widen_table _ _ _ _ bound nextReverse))

theorem initialized_graph_space (E : α → α → Bool) (r : α) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) :
    let arcs := outgoing vertices succ
    let graph := (buildInto arcs indexedEmpty).1
    BuildSpace vertices.length arcs.length indexedEmpty arcs ∧ Exact graph E ∧
      ∃ c, initializeCertificate succ r vertices = some c ∧ ValidCertificate E r c ∧
        TreeSupport r c.tree ∧ Fits c.tree.children c.tree.roots (4*vertices.length) ∧
        c.view.order.length+c.ends.size ≤ 2*vertices.length := by
  let arcs := outgoing vertices succ
  have emptyRows := rows_exact (fun _ _ => false) (indexedEmpty : GraphIndex α) (fun _ => []) (fun _ => [])
    ⟨OrdinaryBFSIndexedCandidateRows.empty_represents,OrdinaryBFSIndexedCandidateRows.empty_represents,
      by simp,by simp,OrdinaryBFSOwnedLinkFrame.empty_support,OrdinaryBFSOwnedLinkFrame.empty_support⟩
  have noArcs : outgoing vertices (rowsOf (indexedEmpty : GraphIndex α).successor) = [] := by
    rw [emptyRows.1]
    simp [outgoing,slots]
  have one : TableFits (indexedEmpty : GraphIndex α).successor vertices.length arcs.length :=
    fit_table _ (fun _ => []) OrdinaryBFSIndexedCandidateRows.empty_represents OrdinaryBFSOwnedLinkFrame.empty_support
      vertices allVertices distinct arcs.length (by rw [←emptyRows.1,noArcs]; simp)
  have other : TableFits (indexedEmpty : GraphIndex α).predecessor vertices.length arcs.length := one
  exact ⟨build_space vertices allVertices distinct arcs.length indexedEmpty (fun _ _ => false) empty_exact arcs
      (by simp [noArcs]) one other,(build_from_rows E vertices allVertices succ rows).1,
    initialized_storage E succ r vertices (allVertices r) (fun _ _ v _ => allVertices v) rows allVertices⟩

def FifoFits (n : Nat) (s : State α) : Prop :=
  s.order.length ≤ n ∧ (∀ v, v ∉ s.order → s.index v = none) ∧
    (∀ depth, depth ∉ s.order.map s.level → s.ends depth = none)

theorem stored_fifo_fits (s : State α) (stored : OrdinaryBFSQueue.Stored s) (vertices : List α)
    (included : s.order ⊆ vertices) : FifoFits vertices.length s := by
  refine ⟨stored.unique.length_le_of_subset included,?_,?_⟩
  · intro v absent
    rw [stored.index v,ite_eq_right absent]
  · intro depth absent
    exact (stored.ends depth).trans ((LevelEnds.at_none _ depth).mpr absent)

inductive RowStates (owner : α) (depth n : Nat) : List α → State α → Prop where
  | stop {s} : FifoFits n s → RowStates owner depth n [] s
  | next {v rest s}
      (before : FifoFits n s)
      (later : RowStates owner depth n rest (if (s.index v).isSome then s else push s owner v depth)) :
      RowStates owner depth n (v::rest) s

theorem row_states (owner : α) (depth : Nat) (row : List α) (s : State α)
    (stored : OrdinaryBFSQueue.Stored s) (vertices : List α) (included : s.order ⊆ vertices)
    (within : row ⊆ vertices) (sorted : ∀ v ∈ s.order, s.level v ≤ depth) :
    RowStates owner depth vertices.length row s := by
  induction row generalizing s with
  | nil => exact .stop (stored_fifo_fits s stored vertices included)
  | cons v rest ih =>
    have here := stored_fifo_fits s stored vertices included
    have remaining : rest ⊆ vertices := fun q mem => within (List.mem_cons_of_mem v mem)
    refine .next here ?_
    by_cases already : v ∈ s.order
    · rw [ite_eq_left ((seen s stored v).2 already)]
      exact ih s stored included remaining sorted
    · rw [ite_eq_right (fun indexed => already ((seen s stored v).1 indexed))]
      have nextStored := push_stored s stored owner v depth already sorted
      have nextIncluded : (push s owner v depth).order ⊆ vertices := by
        intro w mem
        change w ∈ s.order ++ [v] at mem
        rcases List.mem_append.mp mem with prior | new
        · exact included prior
        · exact within (List.mem_cons.mpr (.inl (by simpa using new)))
      have nextSorted : ∀ w ∈ (push s owner v depth).order, (push s owner v depth).level w ≤ depth := by
        intro w mem
        change w ∈ s.order ++ [v] at mem
        rcases List.mem_append.mp mem with prior | new
        · have away : w ≠ v := fun same => already (same ▸ prior)
          simpa [push,away] using sorted w prior
        · have same : w = v := by simpa using new
          subst w
          simp [push]
      exact ih _ nextStored nextIncluded remaining nextSorted

inductive FifoStates (succ : α → List α) (n : Nat) : Nat → Nat → State α → Prop where
  | zero {i s} : FifoFits n s → FifoStates succ n 0 i s
  | stop {fuel i s}
      (fit : FifoFits n s) (done : s.order[i]? = none) :
      FifoStates succ n (fuel+1) i s
  | visit {fuel i s u}
      (read : s.order[i]? = some u) (row : (succ u).length ≤ n)
      (rowTrace : RowStates u (s.level u+1) n (succ u) s)
      (later : FifoStates succ n fuel (i+1) (scan u (s.level u+1) (succ u) s)) :
      FifoStates succ n (fuel+1) i s

theorem fifo_states (E : α → α → Bool) (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (unique : ∀ u, (succ u).Nodup)
    (fuel : Nat) (s : State α) (done pending : List α) (h : Frontier E r vertices s done pending) :
    FifoStates succ vertices.length fuel done.length s := by
  induction fuel generalizing s done pending with
  | zero => exact .zero (stored_fifo_fits s h.stored vertices h.inUniverse)
  | succ fuel ih =>
    cases pending with
    | nil =>
      have no : s.order[done.length]? = none := by simp [h.split]
      exact .stop (stored_fifo_fits s h.stored vertices h.inUniverse) no
    | cons u rest =>
      have read : s.order[done.length]? = some u := by simp [h.split]
      obtain ⟨extra,advance⟩ := step_frontier E r vertices s done rest u (succ u) h
        (fun _ _ v _ => allVertices v) (rows u)
      have rowCap := (unique u).length_le_of_subset (fun v _ => allVertices v)
      have rowTrace := row_states u (s.level u+1) (succ u) s h.stored vertices h.inUniverse
        (fun v _ => allVertices v) (h.band u (by simp))
      have later := ih _ (done ++ [u]) (rest ++ extra) advance
      exact .visit read rowCap rowTrace (by simpa using later)

theorem initialized_fifo_states (E : α → α → Bool) (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (unique : ∀ u, (succ u).Nodup) :
    FifoStates succ vertices.length vertices.length 0 (seed r) :=
  fifo_states E r vertices allVertices succ rows unique vertices.length (seed r) [] [r]
    (seed_frontier E r vertices (allVertices r))

end DynamicLexBFS.OrdinaryBFSIndexedInitializationSpace
