module
public import ArxivBFSNumberingLists
public import OrdinaryBFSIndexedActiveInsertion
public import OrdinaryBFSInitializedHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. For the numbering lower-bound family, the first
indexed sweep visits every parent of level one, even though the inserted
arc changes only the last leaf's earliest parent. -/
namespace DynamicLexBFS.OrdinaryBFSNumberingSweepWitness
open ArxivBFSNumberingFamily ArxivBFSNumberingPolicy ArxivBFSNumberingLists OrdinaryBFSState
open OrdinaryBFSMixedStep OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerExit
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSNumberingSweep Relabel
open OrdinaryBFSIndexedActiveInsertion

def oldOrder (k : Nat) : List (Vertex k) := List.ofFn (outputAt (fun i => i))

theorem old_position (k j : Nat) (within : j < 2*k+1) :
    position (oldOrder k) .root j = outputAt (fun i => i) ⟨j,within⟩ := by
  exact enumerate_position (outputAt (fun i => i)) j (by simpa only [List.length_ofFn] using within)

theorem depth_at (k j : Nat) (within : j < 2*k+1) :
    level (position (oldOrder k) .root j) = if j=0 then 0 else if j≤k then 1 else 2 := by
  rw [old_position k j within]
  by_cases zero : j = 0
  · simp [outputAt,zero,level]
  · by_cases first : j ≤ k <;> simp [outputAt,zero,first,level]

theorem old_rank_level (k : Nat) (s : State (Vertex k)) (ordered : s.order = oldOrder k)
    (valid : Valid (edge false) .root s) (j : Nat) (within : j < 2*k+1) :
    s.level (position s.order .root j) = if j=0 then 0 else if j≤k then 1 else 2 := by
  let v := position s.order .root j
  have length : s.order.length = 2*k+1 := by simp [ordered,oldOrder]
  have present : v ∈ s.order := position_mem s.order .root j (by omega)
  have exactLevel := shortest false v
  have recorded := valid.view.shortest v present
  have equal : s.level v = level v :=
    Nat.le_antisymm (recorded.2 _ exactLevel.1) (exactLevel.2 _ recorded.1)
  change s.level v = _
  dsimp only [v]
  calc
    s.level (position s.order .root j) = level (position s.order .root j) := equal
    _ = _ := by rw [ordered]; exact depth_at k j within

theorem old_vertices (k : Nat) (v : Vertex k) : v ∈ oldOrder k :=
  List.mem_ofFn.mpr ⟨oldInput v,old_output_input v⟩

theorem old_incoming {k : Nat} (p v : Vertex k) (away : v ≠ .root) :
    edge false p v = true ↔ parent false v = some p := by
  cases v <;> cases p <;> simp_all [edge,parent,eq_comm]

theorem old_valid (k : Nat) :
    Valid (edge false) .root (materialize (oldOrder k) (parent false) level) := by
  apply materialize_valid
  · refine ⟨old_bfs,rfl,fun v _ => shortest false v,rfl,?_,
      fun v absent => False.elim (absent (old_vertices k v)),?_⟩
    · intro i j before within
      have wide : j < 2*k+1 := by simpa [oldOrder] using within
      rw [depth_at k i (by omega),depth_at k j wide]
      split <;> split <;> (try omega) <;> split <;> (try omega) <;> split <;> omega
    · intro v _ away
      obtain ⟨p,chosen,arc,_⟩ := earliest_parent false v away
      exact ⟨p,old_vertices k p,arc,chosen,edge_levels false p v arc⟩
  · funext v
    by_cases root : v = .root
    · subst v
      simp [parent,ParentState.first]
    · unfold ParentState.first
      rw [ite_eq_right root]
      cases read : (oldOrder k).find? (fun p => edge false p v) with
      | none =>
        obtain ⟨p,_,arc,_⟩ := earliest_parent false v root
        exact False.elim ((List.find?_eq_none.mp read) p (old_vertices k p) arc)
      | some p =>
        exact (old_incoming p v root).mp (List.find?_some (p := fun u => edge false u v) read)

theorem old_ends (k : Nat) (positive : 0 < k) (s : State (Vertex k))
    (ordered : s.order = oldOrder k) (valid : Valid (edge false) .root s) :
    s.ends 0 = some 1 ∧ s.ends 1 = some (k+1) := by
  have length : s.order.length = 2*k+1 := by simp [ordered,oldOrder]
  have rootMem := position_mem s.order .root 0 (by omega)
  have firstMem := position_mem s.order .root 1 (by omega)
  obtain ⟨rootEnd,readZero⟩ := end_exists _ .root s valid _ rootMem
  obtain ⟨one,readOne⟩ := end_exists _ .root s valid _ firstMem
  rw [old_rank_level k s ordered valid 0 (by omega)] at readZero
  rw [old_rank_level k s ordered valid 1 (by omega)] at readOne
  simp only [ite_true] at readZero
  simp [show 1 ≤ k by omega] at readOne
  have zeroSpec := (level_end _ .root s valid 0 rootEnd readZero).2.2.2
  have oneSpec := (level_end _ .root s valid 1 one readOne).2.2.2
  have rootBefore := zeroSpec 0 (by omega)
  have firstAfter := zeroSpec 1 (by omega)
  have lastBefore := oneSpec k (by omega)
  have nextAfter := oneSpec (k+1) (by omega)
  rw [old_rank_level k s ordered valid 0 (by omega)] at rootBefore
  rw [old_rank_level k s ordered valid 1 (by omega)] at firstAfter
  rw [old_rank_level k s ordered valid k (by omega)] at lastBefore
  rw [old_rank_level k s ordered valid (k+1) (by omega)] at nextAfter
  simp [show 1 ≤ k by omega] at rootBefore firstAfter
  simp [show k ≠ 0 by omega] at lastBefore
  simp [show ¬ k+1 ≤ k by omega] at nextAfter
  rw [readZero,readOne]
  exact ⟨congrArg some (by omega), congrArg some (by omega)⟩

theorem first_sweep_visits (k : Nat) (wide : 3 ≤ k) (c : Certificate (Vertex k))
    (ordered : c.view.order = oldOrder k) (valid : ValidCertificate (edge false) .root c)
    (succ : Vertex k → List (Vertex k)) :
    let x : Vertex k := .a ⟨0,by omega⟩
    let y : Vertex k := .b ⟨k-1,by omega⟩
    ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep 2 ∧
      ∃ run, firstIndexed succ .root c.tree (fromState c.view 1) c.sizes c.ends x y 2 =
        some run ∧ run.run.parents = k := by
  let first : Fin k := ⟨0,by omega⟩
  let last : Fin k := ⟨k-1,by omega⟩
  let x : Vertex k := .a first
  let p : Vertex k := .a last
  let y : Vertex k := .b last
  let s := c.view
  have order : s.order = oldOrder k := ordered
  have length : s.order.length = 2*k+1 := by simp [order,oldOrder]
  have atX : position s.order .root 1 = x := by
    rw [order,old_position k 1 (by omega)]
    simp [outputAt,show 1 ≤ k by omega,x,first]
  have atP : position s.order .root k = p := by
    rw [order,old_position k k (by omega)]
    simp [outputAt,show k ≠ 0 by omega,p,last]
  have atY : position s.order .root (2*k) = y := by
    rw [order,old_position k (2*k) (by omega)]
    have place : (⟨2*k,by omega⟩ : Fin (2*k+1)) = ⟨k+1+last.val,by have := last.isLt; omega⟩ := by
      apply Fin.ext
      dsimp [last]
      omega
    rw [place,output_bottom]
  have indexX := (inverse _ .root s valid.view).2 1 (by omega)
  have indexP := (inverse _ .root s valid.view).2 k (by omega)
  have presentX := position_mem s.order .root 1 (by omega)
  have presentY := position_mem s.order .root (2*k) (by omega)
  rw [atX] at indexX presentX
  rw [atP] at indexP
  rw [atY] at presentY
  have depthX : s.level x = 1 := by
    rw [←atX]
    simpa [show 1 ≤ k by omega] using old_rank_level k s order valid.view 1 (by omega)
  have depthY : s.level y = 2 := by
    rw [←atY]
    simpa [show 2*k ≠ 0 by omega,show ¬ 2*k ≤ k by omega] using
      old_rank_level k s order valid.view (2*k) (by omega)
  have notRoot : y ≠ .root := by simp [y]
  have parentY : s.parent y = some p := by
    obtain ⟨u,_,arc,chosen,_⟩ := valid.view.view.parents y presentY notRoot
    cases u with
    | root => simp [edge,y] at arc
    | b i => simp [edge] at arc
    | a i =>
      have same : i = last := by simpa [edge,y] using arc
      simpa [p,same] using chosen
  have guard : ArxivBFSInsertionGuard.start (guardState s) x y = .sweep 2 := by
    simp [ArxivBFSInsertionGuard.start,guardState,presentX,presentY,depthX,depthY,parentY,
      indexX,indexP,show 1 < k by omega]
  obtain ⟨w,result,done,windowRead,ran,_⟩ :=
    run_first_layer _ succ .root s valid.view c.tree valid.linked c.sizes valid.cached x y 2 guard
  obtain ⟨zero,one⟩ := old_ends k (by omega) s order valid.view
  have read : window s .root x 2 = some ⟨2,k+1,k+2⟩ := by
    simp [window,x,zero,one,Nat.add_assoc]
  have exactWindow : w = ⟨2,k+1,k+2⟩ := Option.some.inj (windowRead.symm.trans read)
  have linkedParent : VirtualTree.parent .root c.tree y = s.parent y := by
    simpa only [VirtualTree.fields,OrdinaryBFSFirstLayerTree.oldFields] using
      congrArg (fun fields : AuxFields.State (Vertex k) => fields.parent y)
        (OrdinaryBFSFirstLayerTree.linked_fields (edge false) .root s c.tree valid.view valid.linked)
  obtain ⟨run,executed,_,_,_,parents,_⟩ := first_refines succ .root s c.tree
    (fromState s 1) rfl c.sizes c.ends valid.endpoints x y 2
    linkedParent w windowRead 2 indexX result ran
  change _ ∧ ∃ res, firstIndexed succ .root c.tree (fromState s 1) c.sizes c.ends x y 2 =
    some res ∧ res.run.parents = k
  refine ⟨guard,run,executed,?_⟩
  rw [parents,exactWindow]
  simp
  omega

theorem family_sweep (k : Nat) (wide : 3 ≤ k) :
    let x : Vertex k := .a ⟨0,by omega⟩
    let y : Vertex k := .b ⟨k-1,by omega⟩
    let succ := fun u => (oldOrder k).filter (edge true u)
    (∀ u v, v ∈ succ u ↔ Dynamic.update true (edge false) x y u v = true) ∧
    x ≠ .a ⟨k-1,by omega⟩ ∧
    (∀ p, edge true p y = true ↔ p = x ∨ p = .a ⟨k-1,by omega⟩) ∧
    ∃ c : Certificate (Vertex k), c.view.order = oldOrder k ∧ ValidCertificate (edge false) .root c ∧
      ArxivBFSInsertionGuard.start (guardIndexed .root c.tree (fromState c.view 1)) x y = .sweep 2 ∧
      ∃ run, firstIndexed succ .root c.tree (fromState c.view 1) c.sizes c.ends x y 2 =
        some run ∧ run.run.parents = k := by
  let first : Fin k := ⟨0,by omega⟩
  let last : Fin k := ⟨k-1,by omega⟩
  let s := materialize (oldOrder k) (parent false) level
  have valid : Valid (edge false) .root s := old_valid k
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    rw [← insertion_graph k (by omega)]
    simp [old_vertices]
  · intro equal
    have ranks := congrArg Fin.val (Vertex.a.inj equal)
    change 0=k-1 at ranks
    omega
  · intro p
    cases p with
    | root => simp [edge]
    | b i => simp [edge]
    | a i =>
      have lastValue : last.val+1=k := by dsimp [last]; omega
      change edge true (.a i) (.b last) = true ↔ Vertex.a i = .a first ∨ Vertex.a i = .a last
      have firstValue : i.val=0 ↔ i=first := by
        change i.val=first.val ↔ i=first
        exact Fin.ext_iff.symm
      simp [edge,lastValue,firstValue,or_comm]
  · obtain ⟨linked,_,physical,sizes⟩ := OrdinaryBFSLinkedInit.link_order_correct _ .root s valid
    obtain ⟨ends,_⟩ := OrdinaryBFSInitialBoundaries.boundary_array_correct _ .root s valid
    let c : Certificate (Vertex k) := ⟨s,linked.tree,linked.sizes,OrdinaryBFSInitialBoundaries.boundaryArray s⟩
    have stored : ValidCertificate (edge false) .root c := ⟨valid,physical,sizes,ends⟩
    obtain ⟨guard,visits⟩ := first_sweep_visits k wide c rfl stored (fun u => (oldOrder k).filter (edge true u))
    refine ⟨c,rfl,stored,?_,visits⟩
    rw [guard_refines (edge false) .root c.view stored.view c.tree stored.linked _ rfl]
    exact guard

end DynamicLexBFS.OrdinaryBFSNumberingSweepWitness
