module
public import OrdinaryBFSQueueInvariant

@[expose] public section

set_option autoImplicit false

/-! S05.state, for BFS:14 and BFS:18–20. The ordinary FIFO initializer
reads each reached vertex's adjacency row once, marks a vertex on enqueue
and writes all maintained fields as the vertex is discovered. -/
namespace DynamicLexBFS.OrdinaryBFSInitialize
open OrdinaryBFSState OrdinaryBFSQueue OrdinaryBFSQueueInvariant
open ArxivBFSBridge Completion Relabel
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  state : State α
  read : Nat
  adjacencyVisits : Nat

def run (succ : α → List α) : Nat → Nat → State α → Result α
  | 0, i, s => ⟨s,i,0⟩
  | fuel+1, i, s =>
    match s.order[i]? with
    | none => ⟨s,i,0⟩
    | some u =>
      let row := succ u
      let out := run succ fuel (i+1) (scan u (s.level u+1) row s)
      ⟨out.state,out.read,row.length + out.adjacencyVisits⟩

def initializeBFS (succ : α → List α) (r : α) (vertices : List α) : Result α :=
  run succ vertices.length 0 (seed r)

theorem finished (E : α → α → Bool) (r : α) (V : List α) (s : State α) (done : List α)
    (h : Frontier E r V s done []) : Valid E r s := by
  have full : s.order = done := by simpa using h.split
  have rootMem : r ∈ s.order := head_mem s.order r h.root
  have allEdges : ∀ u ∈ s.order, ∀ v, E u v = true → v ∈ s.order ∧ s.level v ≤ s.level u + 1 := by
    simpa only [←full] using h.edges
  have reachable : ∀ v, Reachable E r v ↔ v ∈ s.order := by
    intro v
    constructor
    · intro hit
      induction hit with
      | root => exact rootMem
      | step _ edge ih => exact (allEdges _ ih _ edge).1
    · intro hv
      exact Metric.walk_reachable E r (h.walks v hv)
  have lower (v : α) (n : Nat) (walk : Metric.Walk E r v n) : v ∈ s.order ∧ s.level v ≤ n := by
    induction walk with
    | root => exact ⟨rootMem, by rw [h.rootLevel]; exact Nat.le_refl 0⟩
    | step _ edge ih =>
      obtain ⟨member, le⟩ := allEdges _ ih.1 _ edge
      exact ⟨member, by omega⟩
  have first : s.parent = ParentState.first E r s.order := by
    rw [full]
    exact h.earliest
  refine ⟨?_,first,h.stored.children,h.stored.index,h.stored.ends⟩
  refine ⟨⟨h.root,h.stored.unique,reachable,?_⟩,?_,?_,h.rootLevel,
    sorted_indices s h.stored r,?_,?_⟩
  · intro i j k hij hjk hk yes no
    have hi : i < done.length := by rw [←full]; omega
    exact h.triple i j k hi hij hjk hk yes no
  · simp [first,ParentState.first]
  · intro v hv
    exact ⟨h.walks v hv, fun n walk => (lower v n walk).2⟩
  · intro v hv
    rw [first,ParentState.first]
    split
    · rfl
    · apply List.find?_eq_none.mpr
      intro p hp edge
      exact hv (allEdges p hp v edge).1
  · intro v hv hn
    obtain ⟨p,hp,arc,parent,depth⟩ := h.parents v hv hn
    exact ⟨p,full.symm ▸ hp,arc,parent,depth⟩

theorem run_spec (E : α → α → Bool) (succ : α → List α) (r : α) (V : List α)
    (closed : Closed E V) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (fuel : Nat) (s : State α) (done pending : List α)
    (h : Frontier E r V s done pending) (enough : V.length ≤ done.length+fuel) :
    let out := run succ fuel done.length s
    Valid E r out.state ∧ out.read = out.state.order.length ∧ out.state.order ⊆ V ∧
      (done.map (fun v => (succ v).length)).sum + out.adjacencyVisits =
        (out.state.order.map (fun v => (succ v).length)).sum := by
  induction fuel generalizing s done pending with
  | zero =>
    have room := h.stored.unique.length_le_of_subset h.inUniverse
    rw [h.split,List.length_append] at room
    have empty : pending = [] := List.length_eq_zero_iff.mp (by omega)
    subst pending
    have full : s.order = done := by simpa using h.split
    exact ⟨finished E r V s done h,(congrArg List.length full).symm,h.inUniverse,by simp [run,full]⟩
  | succ fuel ih =>
    cases pending with
    | nil =>
      have full : s.order = done := by simpa using h.split
      have endRow : s.order[done.length]? = none := by simp [full]
      simp only [run,endRow]
      exact ⟨finished E r V s done h,(congrArg List.length full).symm,h.inUniverse,by simp [full]⟩
    | cons u pending =>
      have next : s.order[done.length]? = some u := by
        rw [h.split]
        simp
      obtain ⟨extra, advanced⟩ := step_frontier E r V s done pending u (succ u) h closed (rows u)
      have count : (done ++ [u]).length = done.length+1 := by simp
      have fits : V.length ≤ (done ++ [u]).length+fuel := by rw [count]; omega
      have claims := ih _ _ _ advanced fits
      rw [count] at claims
      simp only [run,next]
      refine ⟨claims.1,claims.2.1,claims.2.2.1,?_⟩
      have charge := claims.2.2.2
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at charge
      simpa only [Nat.add_assoc] using charge

theorem initialize_correct (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (hr : r ∈ vertices) (closed : Closed E vertices)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) :
    let out := initializeBFS succ r vertices
    Valid E r out.state ∧ out.read = out.state.order.length ∧ out.state.order ⊆ vertices ∧
      out.adjacencyVisits = (out.state.order.map (fun v => (succ v).length)).sum := by
  have result := run_spec E succ r vertices closed rows vertices.length (seed r) [] [r]
    (seed_frontier E r vertices hr) (by simp)
  simpa only [initializeBFS,List.length_nil,List.map_nil,List.sum_nil,Nat.zero_add] using result

end DynamicLexBFS.OrdinaryBFSInitialize
