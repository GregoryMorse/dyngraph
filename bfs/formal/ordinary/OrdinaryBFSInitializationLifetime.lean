module
public import OrdinaryBFSIndexedInitializationSpace
public import OrdinaryBFSInitializationCost
public import OrdinaryBFSReparentSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:08 and BFS:14. The physical initializer follows the source order
computed by its actual FIFO. Its partial linked tree stays sparse while
the source remains resident. This covers the temporary tree state before
the final level boundary array is produced. -/
namespace DynamicLexBFS.OrdinaryBFSInitializationLifetime
open OrdinaryBFSState OrdinaryBFSVirtualTreeStorage OrdinaryBFSReparentSpace
open OrdinaryBFSLinkedInit OrdinaryBFSLinkedInitStep OrdinaryBFSInitialCertificateStorage
open OrdinaryBFSInitializationCost OrdinaryBFSIndexedInitializationSpace
open OrdinaryBFSInitialBoundaries OrdinaryBFSInitializedHistory OrdinaryBFSMixedStep OrdinaryBFSInitialize
open OrdinaryBFSGraphEdit OrdinaryBFSGraphHistory OrdinaryBFSAdjacencyStorage
open OrdinaryBFSRowCounts (sizeChangeUnits)
variable {α : Type} [DecidableEq α]

inductive LinkStages (r : α) (source : State α) (n : Nat) : List α → Buffer α → Buffer α → Prop where
  | stop {b} (fit : Fits b.tree.children b.tree.roots (4*n)) : LinkStages r source n [] b b
  | visit {v rest p b final}
      (parent : source.parent v = some p)
      (fit : Fits b.tree.children b.tree.roots (4*n))
      (relocate : ReparentFits r p v b.tree n)
      (tail : LinkStages r source n rest (append r b p v) final) : LinkStages r source n (v::rest) b final

theorem linked_stages (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (done rest : List α) (b : Buffer α)
    (split : source.order = done ++ rest) (root : r ∈ done)
    (stored : Stored r source done b) (support : TreeSupport r b.tree) :
    ∃ out units, linkMetered r source rest b = some (out,units) ∧
      LinkStages r source vertices.length rest b out := by
  induction rest generalizing done b with
  | nil => exact ⟨b,1,rfl,.stop (tree_address_bound r b.tree vertices all support)⟩
  | cons v rest ih =>
    have included : v ∈ source.order := by rw [split]; simp
    have fresh : v ∉ done := by
      have distinct := valid.view.bfs.2.1
      rw [split] at distinct
      exact fun seen => (List.nodup_append.mp distinct).2.2 v seen v (by simp) rfl
    have away : v ≠ r := fun same => fresh (same.symm ▸ root)
    obtain ⟨p,_,_,parent,tight⟩ := valid.view.parents v included away
    have order := (earlier_parent E r source valid v p included away parent).2
    have rank : source.order.idxOf v = done.length := by
      rw [split,List.idxOf_append,ite_eq_right fresh]
      simp
    have owns : p ∈ done := by
      by_cases prior : p ∈ done
      · exact prior
      · rw [rank,split,List.idxOf_append,ite_eq_right prior] at order
        omega
    have checked := append_stored r source done b p v stored root owns fresh parent tight
    have nextSupport := reparent_supported r b.tree p v stored.model away support
    obtain ⟨out,units,executed,trace⟩ := ih (done ++ [v]) (append r b p v)
      (by simpa only [List.append_assoc,List.singleton_append] using split)
      (List.mem_append_left _ root) checked nextSupport
    refine ⟨out,units+(VirtualReparent.reparent r b.tree p v).2+sizeChangeUnits none (some p)+8,?_,
      .visit parent (tree_address_bound r b.tree vertices all support)
      (reparent_stages r p v b.tree stored.model away support vertices all) trace⟩
    simp [linkMetered,parent,executed]

theorem initialization_lifetime (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup) :
    let arcs := outgoing vertices succ
    let graph := (buildInto arcs indexedEmpty).1
    let n := vertices.length
    ∃ c units linked linkUnits,
      BuildSpace n arcs.length indexedEmpty arcs ∧
      FifoStates succ n n 0 (OrdinaryBFSQueue.seed r) ∧
      linkMetered r c.view c.view.order.tail (OrdinaryBFSLinkedInit.seed r) = some (linked,linkUnits) ∧
      LinkStages r c.view n c.view.order.tail (OrdinaryBFSLinkedInit.seed r) linked ∧ linked.tree = c.tree ∧
      initializeCertificate succ r vertices = some c ∧ initializeMetered succ r vertices = some (c,units) ∧
      Maintains E r ⟨graph,c⟩ ∧ CutFits vertices ⟨graph,c⟩ ∧ units ≤ 100*(1+n+arcs.length) := by
  let arcs := outgoing vertices succ
  let graph := (buildInto arcs indexedEmpty).1
  obtain ⟨built,graphExact,c,source,valid,sparse,_,_⟩ := initialized_graph_space E r vertices all unique succ rows
  obtain ⟨c',units,source',metered,_,cost⟩ := initialization_cost E r vertices all succ rows distinct
  have same : c' = c := Option.some.inj (source'.symm.trans source)
  subst c'
  have head := valid.view.view.bfs.1
  have shape : ∃ tail, c.view.order = r::tail := by
    cases order : c.view.order with
    | nil => simp [order] at head
    | cons first rest => exact ⟨rest,by simpa [order] using head⟩
  obtain ⟨tail,ordered⟩ := shape
  obtain ⟨linked,linkUnits,ranked,trace⟩ := linked_stages E r c.view valid.view vertices all [r] tail
    (OrdinaryBFSLinkedInit.seed r) ordered (by simp) (root_stored E r c.view valid.view) (root_supported r)
  have exactTail : c.view.order.tail = tail := by rw [ordered,List.tail_cons]
  rw [←exactTail] at ranked trace
  have treeResult : linked.tree = c.tree := by
    have fifo : (runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)).1 = initializeBFS succ r vertices :=
      (fifo_cost E r vertices all succ rows distinct).1
    have view : (initializeBFS succ r vertices).state = c.view := by
      cases built : linkOrder r (initializeBFS succ r vertices).state with
      | none => simp [initializeCertificate,built] at source
      | some b =>
        have out : (⟨(initializeBFS succ r vertices).state,b.tree,b.sizes,
            boundaryArray (initializeBFS succ r vertices).state⟩ : Certificate α) = c := by
          simpa [initializeCertificate,built] using source
        exact congrArg Certificate.view out
    have eq : (⟨c.view,linked.tree,linked.sizes,boundaryArray c.view⟩ : Certificate α) = c := by
      have computed := metered
      simp [initializeMetered,fifo,view,ranked] at computed
      exact computed.1
    exact congrArg Certificate.tree eq
  have validState : Maintains E r ⟨graph,c⟩ := ⟨graphExact,valid,sparse⟩
  exact ⟨c,units,linked,linkUnits,built,initialized_fifo_states E r vertices all succ rows distinct,
    ranked,trace,treeResult,source,metered,validState,persistent_fit E r vertices all unique _ validState,cost⟩

end DynamicLexBFS.OrdinaryBFSInitializationLifetime
