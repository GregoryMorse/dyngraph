module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSInitializedHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Establish the support invariant on the
certificate returned by the actual initialization, including its two
numbered arrays at the return. -/
namespace DynamicLexBFS.OrdinaryBFSInitialCertificateStorage
open OrdinaryBFSState OrdinaryBFSLinkedInit OrdinaryBFSLinkedInitStep OrdinaryBFSInitialize
open OrdinaryBFSInitializedHistory OrdinaryBFSInitialBoundaries OrdinaryBFSMixedStep OrdinaryBFSVirtualTreeStorage
open Completion (Closed)
variable {α : Type} [DecidableEq α]

theorem root_supported (r : α) : TreeSupport r (seed r).tree :=
  ⟨OrdinaryBFSChildFamilyStorage.empty_supported,OrdinaryBFSChildFamilyStorage.empty_supported⟩

theorem run_supported (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source)
    (done remaining : List α) (b : Buffer α) (split : source.order = done ++ remaining)
    (root : r ∈ done) (stored : Stored r source done b) (before : TreeSupport r b.tree) :
    ∃ out, run r source remaining b = some out ∧ TreeSupport r out.tree := by
  induction remaining generalizing done b with
  | nil => exact ⟨b,rfl,before⟩
  | cons v rest ih =>
    have included : v ∈ source.order := by rw [split]; simp
    have fresh : v ∉ done := by
      have distinct := valid.view.bfs.2.1
      rw [split] at distinct
      exact fun seen => (List.nodup_append.mp distinct).2.2 v seen v (by simp) rfl
    have away : v ≠ r := fun same => fresh (same.symm ▸ root)
    obtain ⟨p,_,_,edge,tight⟩ := valid.view.parents v included away
    have ranks := (earlier_parent E r source valid v p included away edge).2
    have rank : source.order.idxOf v = done.length := by
      rw [split,List.idxOf_append,ite_eq_right fresh]
      simp
    have owns : p ∈ done := by
      by_cases prior : p ∈ done
      · exact prior
      · rw [rank,split,List.idxOf_append,ite_eq_right prior] at ranks
        omega
    have checked := append_stored r source done b p v stored root owns fresh edge tight
    have supported := reparent_supported r b.tree p v stored.model away before
    obtain ⟨out,executed,preserved⟩ := ih (done ++ [v]) (append r b p v)
      (by simpa only [List.append_assoc,List.singleton_append] using split)
      (List.mem_append_left _ root) checked supported
    exact ⟨out,by simpa [OrdinaryBFSLinkedInit.run,edge] using executed,preserved⟩

theorem link_supported (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source)
    (linked : Buffer α) (executed : linkOrder r source = some linked) : TreeSupport r linked.tree := by
  have head := valid.view.bfs.1
  have shape : ∃ tail, source.order = r::tail := by
    cases order : source.order with
    | nil => simp [order] at head
    | cons first rest => exact ⟨rest,by simpa [order] using head⟩
  obtain ⟨tail,ordered⟩ := shape
  obtain ⟨out,ran,sparse⟩ := run_supported E r source valid [r] tail (seed r) ordered (by simp)
    (root_stored E r source valid) (root_supported r)
  have same : out = linked := by
    apply Option.some.inj
    simpa only [linkOrder,ordered,List.tail_cons,ran] using executed
  exact same ▸ sparse

theorem initialized_storage (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (allVertices : ∀ v, v ∈ vertices) :
    ∃ c, initializeCertificate succ r vertices = some c ∧ ValidCertificate E r c ∧ TreeSupport r c.tree ∧
      Fits c.tree.children c.tree.roots (4*vertices.length) ∧
      c.view.order.length+c.ends.size ≤ 2*vertices.length := by
  obtain ⟨c,executed,valid,kept,ends⟩ := initialize_certificate_correct E succ r vertices root closed rows
  let result := initializeBFS succ r vertices
  cases built : linkOrder r result.state with
  | none =>
    have noLink : linkOrder r (initializeBFS succ r vertices).state = none := built
    simp [initializeCertificate,noLink] at executed
  | some b =>
    have ran : linkOrder r (initializeBFS succ r vertices).state = some b := built
    have shape : (⟨result.state,b.tree,b.sizes,boundaryArray result.state⟩ : Certificate α) = c := by
      simpa [initializeCertificate,ran,result] using executed
    have sourceValid : Valid E r result.state := by
      rw [←shape] at valid
      exact valid.view
    have supported := link_supported E r result.state sourceValid b built
    have length := valid.view.view.bfs.2.1.length_le_of_subset kept
    have sparse : TreeSupport r c.tree := by rw [←shape]; exact supported
    exact ⟨c,executed,valid,sparse,tree_address_bound r c.tree _ allVertices sparse,by omega⟩

end DynamicLexBFS.OrdinaryBFSInitialCertificateStorage
