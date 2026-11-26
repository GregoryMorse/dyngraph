module
public import OrdinaryBFSIndexedInitializationSpace
public import OrdinaryBFSTreeUnits

@[expose] public section

set_option autoImplicit false

/-! BFS:08 and S07.cost. Charge the actual FIFO initializer by empty/row
tests, scanned adjacency entries, and discoveries. The additional linking
pass charges actual linked-tree edits. Array and map operations use the
same unit-dictionary word-RAM model as the dynamic operation accounting. -/
namespace DynamicLexBFS.OrdinaryBFSInitializationCost
open OrdinaryBFSState OrdinaryBFSInitialize OrdinaryBFSAdjacencyStorage
open OrdinaryBFSGraphHistory OrdinaryBFSInitialBoundaries OrdinaryBFSTreeUnits
open OrdinaryBFSRowCounts OrdinaryBFSMixedStep OrdinaryBFSInitializedHistory
open OrdinaryBFSIndexedInitializationSpace
variable {α : Type} [DecidableEq α]

def scanMetered (owner : α) (depth : Nat) : List α → State α → State α × Nat
  | [], s => (s,1)
  | v::rest, s =>
    let seen := (s.index v).isSome
    let tail := scanMetered owner depth rest (if seen then s else OrdinaryBFSQueue.push s owner v depth)
    (tail.1,tail.2+(if seen then 4 else 20))

theorem scan_cost (owner : α) (depth : Nat) (row : List α) (s : State α) :
    let out := scanMetered owner depth row s
    out.1 = OrdinaryBFSQueue.scan owner depth row s ∧ out.2 ≤ 20*row.length+1 := by
  induction row generalizing s with
  | nil => exact ⟨rfl,by simp [scanMetered]⟩
  | cons v rest ih =>
    cases seen : (s.index v).isSome with
    | false =>
      obtain ⟨shape,units⟩ := ih (OrdinaryBFSQueue.push s owner v depth)
      simp [scanMetered,OrdinaryBFSQueue.scan,seen,shape]
      omega
    | true =>
      obtain ⟨shape,units⟩ := ih s
      simp [scanMetered,OrdinaryBFSQueue.scan,seen,shape]
      omega

def runMetered (succ : α → List α) : Nat → Nat → State α → Result α × Nat
  | 0, i, s => (⟨s,i,0⟩,1)
  | fuel+1, i, s =>
    match s.order[i]? with
    | none => (⟨s,i,0⟩,4)
    | some u =>
      let row := succ u
      let scan := scanMetered u (s.level u+1) row s
      let tail := runMetered succ fuel (i+1) scan.1
      (⟨tail.1.state,tail.1.read,row.length+tail.1.adjacencyVisits⟩,8+scan.2+tail.2)

theorem run_cost (succ : α → List α) (fuel i : Nat) (s : State α) :
    let out := runMetered succ fuel i s
    out.1 = run succ fuel i s ∧ i ≤ out.1.read ∧
      out.2 ≤ 9*(out.1.read-i)+20*out.1.adjacencyVisits+4 := by
  induction fuel generalizing i s with
  | zero => exact ⟨rfl,Nat.le_refl _,by simp [runMetered]⟩
  | succ fuel ih =>
    cases read : s.order[i]? with
    | none => simp [runMetered,run,read]
    | some u =>
      let scanned := scanMetered u (s.level u+1) (succ u) s
      let tail := runMetered succ fuel (i+1) scanned.1
      have ⟨scanEq,scanUnits⟩ := scan_cost u (s.level u+1) (succ u) s
      have ⟨tailEq,cursor,units⟩ := ih (i+1) scanned.1
      have matchTail : tail.1 = run succ fuel (i+1) (OrdinaryBFSQueue.scan u (s.level u+1) (succ u) s) := by
        change tail.1 = _
        rw [show tail.1 = _ from tailEq,show scanned.1 = _ from scanEq]
      simp only [runMetered,run,read]
      change (⟨tail.1.state,tail.1.read,(succ u).length+tail.1.adjacencyVisits⟩ : Result α) = _ ∧
        i ≤ tail.1.read ∧ 8+scanned.2+tail.2 ≤
          9*(tail.1.read-i)+20*((succ u).length+tail.1.adjacencyVisits)+4
      exact ⟨by rw [matchTail],by change i+1 ≤ tail.1.read at cursor; omega,by
        change scanned.2 ≤ 20*(succ u).length+1 at scanUnits
        change i+1 ≤ tail.1.read at cursor
        change tail.2 ≤ 9*(tail.1.read-(i+1))+20*tail.1.adjacencyVisits+4 at units
        omega⟩

omit [DecidableEq α] in
theorem outgoing_length (vertices : List α) (succ : α → List α) :
    (outgoing vertices succ).length = (vertices.map (fun u => (succ u).length)).sum := by
  induction vertices with
  | nil => rfl
  | cons u rest ih => simpa only [outgoing,slots,List.flatMap_cons,List.length_append,List.length_map,
      List.map_cons,List.sum_cons] using congrArg ((succ u).length + ·) ih

theorem fifo_cost (E : α → α → Bool) (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (edges : ∀ u v, v ∈ succ u ↔ E u v = true) (unique : ∀ u, (succ u).Nodup) :
    let m := (outgoing vertices succ).length
    let out := runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)
    out.1 = initializeBFS succ r vertices ∧ Valid E r out.1.state ∧
      out.1.read ≤ vertices.length ∧ out.1.adjacencyVisits ≤ m ∧
      12+out.2 ≤ 20*(1+vertices.length+m) := by
  obtain ⟨shape,_,cost⟩ := run_cost succ vertices.length 0 (OrdinaryBFSQueue.seed r)
  let answer := initializeBFS succ r vertices
  have ⟨valid,read,included,count⟩ := initialize_correct E succ r vertices (allVertices r)
    (fun _ _ v _ => allVertices v) edges
  have visitedCap := valid.view.bfs.2.1.length_le_of_subset included
  have noDuplicate := slots_nodup (fun u v => (u,v)) succ (fun _ _ _ _ eq => Prod.mk.inj eq) unique
    answer.state.order valid.view.bfs.2.1
  have support : outgoing answer.state.order succ ⊆ outgoing vertices succ := by
    rintro ⟨u,v⟩ hit
    exact (out_member E vertices succ edges u v).2 ⟨allVertices u,
      ((out_member E answer.state.order succ edges u v).1 hit).2⟩
  have adjacency := noDuplicate.length_le_of_subset support
  change (outgoing answer.state.order succ).length ≤ (outgoing vertices succ).length at adjacency
  rw [outgoing_length answer.state.order,←count] at adjacency
  let out := runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)
  change out.1 = answer at shape
  change out.2 ≤ 9*(out.1.read-0)+20*out.1.adjacencyVisits+4 at cost
  rw [shape] at cost
  change answer.adjacencyVisits ≤ (outgoing vertices succ).length at adjacency
  have readCap : answer.read ≤ vertices.length := read.symm ▸ visitedCap
  change out.1 = answer ∧ Valid E r out.1.state ∧ out.1.read ≤ vertices.length ∧
    out.1.adjacencyVisits ≤ (outgoing vertices succ).length ∧
      12+out.2 ≤ 20*(1+vertices.length+(outgoing vertices succ).length)
  rw [shape]
  exact ⟨rfl,valid,readCap,adjacency,by omega⟩

def linkMetered (r : α) (source : State α) :
    List α → OrdinaryBFSLinkedInit.Buffer α → Option (OrdinaryBFSLinkedInit.Buffer α × Nat)
  | [], b => some (b,1)
  | v::rest, b => do
    let p ← source.parent v
    let linked ← linkMetered r source rest (OrdinaryBFSLinkedInit.append r b p v)
    return (linked.1,linked.2+(VirtualReparent.reparent r b.tree p v).2+sizeChangeUnits none (some p)+8)

theorem links_cost (r : α) (source : State α) (row : List α) (b : OrdinaryBFSLinkedInit.Buffer α)
    (after : OrdinaryBFSLinkedInit.Buffer α) (ran : OrdinaryBFSLinkedInit.run r source row b = some after) :
    ∃ units, linkMetered r source row b = some (after,units) ∧ units ≤ 53*row.length+1 := by
  induction row generalizing b with
  | nil =>
    cases ran
    exact ⟨1,rfl,by simp⟩
  | cons v rest ih =>
    cases parent : source.parent v with
    | none => simp [OrdinaryBFSLinkedInit.run,parent] at ran
    | some p =>
      have next : OrdinaryBFSLinkedInit.run r source rest (OrdinaryBFSLinkedInit.append r b p v) = some after := by
        simpa [OrdinaryBFSLinkedInit.run,parent] using ran
      obtain ⟨units,actual,cap⟩ := ih _ next
      have tree := reparent_units r p v b.tree
      have slots := size_charge (none : Option α) (some p)
      refine ⟨units+(VirtualReparent.reparent r b.tree p v).2+sizeChangeUnits none (some p)+8,?_,?_⟩
      · simp [linkMetered,parent,actual]
      · simp only [List.length_cons]
        omega

/-- Seed the logical FIFO and physical tree, then build the level ends
with one depth scan and one indexed read and write per emitted endpoint. -/
def initializeMetered (succ : α → List α) (r : α) (vertices : List α) : Option (Certificate α × Nat) := do
  let fifo := runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)
  let source := fifo.1.state
  let linked ← linkMetered r source source.order.tail (OrdinaryBFSLinkedInit.seed r)
  let ends := boundaryArray source
  let boundaries := 5*source.order.length+5*ends.size
  return (⟨source,linked.1.tree,linked.1.sizes,ends⟩,32+fifo.2+linked.2+boundaries)

theorem initialization_cost (E : α → α → Bool) (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (edges : ∀ u v, v ∈ succ u ↔ E u v = true) (unique : ∀ u, (succ u).Nodup) :
    let m := (outgoing vertices succ).length
    ∃ c units,
      initializeCertificate succ r vertices = some c ∧ initializeMetered succ r vertices = some (c,units) ∧
      ValidCertificate E r c ∧ units ≤ 100*(1+vertices.length+m) := by
  let fifo := runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)
  let source := (initializeBFS succ r vertices).state
  obtain ⟨computed,valid,read,_,cost⟩ := fifo_cost E r vertices allVertices succ edges unique
  obtain ⟨_,cursor,_,_⟩ := initialize_correct E succ r vertices (allVertices r) (fun _ _ v _ => allVertices v) edges
  rw [computed,cursor] at read
  rw [computed] at valid
  have before : source.order.length ≤ vertices.length := read
  have fitted : (boundaryArray source).size ≤ vertices.length :=
    Nat.le_trans (boundary_array_correct E r source valid).2 before
  obtain ⟨linked,ran,_,_⟩ := OrdinaryBFSLinkedInit.link_order_correct E r source valid
  obtain ⟨linkedUnits,evaluated,linkedCost⟩ := links_cost r source source.order.tail (OrdinaryBFSLinkedInit.seed r)
    linked ran
  have linkedBound : linkedUnits ≤ 53*vertices.length+1 := by
    have shorter : source.order.tail.length ≤ source.order.length := by rw [List.length_tail]; omega
    omega
  obtain ⟨c,original,certificate,_⟩ := initialize_certificate_correct E succ r vertices (allVertices r)
    (fun _ _ v _ => allVertices v) edges
  let total := 32+fifo.2+linkedUnits+(5*source.order.length+5*(boundaryArray source).size)
  have same : (⟨source,linked.tree,linked.sizes,boundaryArray source⟩ : Certificate α) = c := by
    simpa [initializeCertificate,source,ran] using original
  refine ⟨c,total,original,?_,certificate,?_⟩
  · unfold initializeMetered
    change (do let linked ← linkMetered r fifo.1.state fifo.1.state.order.tail (OrdinaryBFSLinkedInit.seed r)
               pure ((⟨fifo.1.state,linked.1.tree,linked.1.sizes,boundaryArray fifo.1.state⟩ : Certificate α),
                  32+fifo.2+linked.2+(5*fifo.1.state.order.length+5*(boundaryArray fifo.1.state).size))) = _
    rw [show fifo.1 = initializeBFS succ r vertices from computed]
    change (do let linked ← linkMetered r source source.order.tail (OrdinaryBFSLinkedInit.seed r)
               pure ((⟨source,linked.1.tree,linked.1.sizes,boundaryArray source⟩ : Certificate α),
                  32+fifo.2+linked.2+(5*source.order.length+5*(boundaryArray source).size))) = _
    simp [evaluated,same,total]
  · change 12+fifo.2 ≤ 20*(1+vertices.length+(outgoing vertices succ).length) at cost
    dsimp only [total]
    omega

end DynamicLexBFS.OrdinaryBFSInitializationCost
