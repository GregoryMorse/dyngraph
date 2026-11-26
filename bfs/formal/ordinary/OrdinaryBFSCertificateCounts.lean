module
public import OrdinaryBFSMixedLinkStorage
public import OrdinaryBFSHistoryQueries
public import OrdinaryBFSAdjacencyStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Count the actual persistent boundary
slots and inverse numbering at every certified mixed-history endpoint.
The boundary proof uses the presence of a vertex at every stored level. -/
namespace DynamicLexBFS.OrdinaryBFSCertificateCounts
open OrdinaryBFSMixedStep OrdinaryBFSMixedHistory OrdinaryBFSMixedLinkStorage
open OrdinaryBFSHistoryQueries OrdinaryBFSVirtualTreeStorage OrdinaryBFSAdjacencyStorage
variable {α : Type} [DecidableEq α]

theorem boundaries_le_order (E : α → α → Bool) (r : α) (c : Certificate α)
    (valid : ValidCertificate E r c) : c.ends.size ≤ c.view.order.length := by
  have kept : List.range c.ends.size ⊆ c.view.order.map c.view.level := by
    intro k present
    have inside : k < c.ends.size := List.mem_range.mp present
    by_cases listed : k ∈ c.view.order.map c.view.level
    · exact listed
    · have absent := (LevelEnds.at_none (c.view.order.map c.view.level) k).mpr listed
      have occupied : c.ends[k]? = some c.ends[k] := Array.getElem?_eq_getElem inside
      rw [valid.endpoints,valid.view.ends,absent] at occupied
      cases occupied
  have bound := (List.nodup_range (n := c.ends.size)).length_le_of_subset kept
  simpa only [List.length_range,List.length_map] using bound

theorem certificate_link_and_array_bound (E : α → α → Bool) (r : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (sparse : TreeSupport r c.tree) :
    ∃ childKeys rootKeys,
      OrdinaryBFSChildFamilyStorage.DefaultOutside c.tree.children childKeys ∧
      OrdinaryBFSChildFamilyStorage.DefaultOutside c.tree.roots rootKeys ∧
      childKeys.length+rootKeys.length+c.view.order.length+c.ends.size ≤ 6*vertices.length := by
  obtain ⟨childKeys,rootKeys,children,roots,linkCount⟩ :=
    tree_address_bound r c.tree vertices allVertices sparse
  have orderCount := valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => allVertices v)
  have endCount := boundaries_le_order E r c valid
  exact ⟨childKeys,rootKeys,children,roots,by omega⟩

theorem admitted_prefix (r : α) (vertices : List α) (E : α → α → Bool) (passed pending : List (Update α))
    (input : Admitted r vertices E (passed ++ pending)) : Admitted r vertices E passed := by
  induction passed generalizing E with
  | nil => trivial
  | cons op rest ih =>
    exact ⟨input.1,ih (graphAfter E op) input.2⟩

theorem cut_storage (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Completion.Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (allVertices : ∀ v, v ∈ vertices) (passed pending : List (Update α))
    (input : Admitted r vertices E (passed ++ pending)) (start final : Certificate α)
    (initialized : OrdinaryBFSInitializedHistory.initializeCertificate succ r vertices = some start)
    (run : CheckedExecution r vertices E start (passed ++ pending) final) :
    ∃ middle, CheckedExecution r vertices E start passed middle ∧
      CheckedExecution r vertices (graphAfterHistory E passed) middle pending final ∧
      ValidCertificate (graphAfterHistory E passed) r middle ∧ TreeSupport r middle.tree ∧
      ∃ childKeys rootKeys,
        OrdinaryBFSChildFamilyStorage.DefaultOutside middle.tree.children childKeys ∧
        OrdinaryBFSChildFamilyStorage.DefaultOutside middle.tree.roots rootKeys ∧
        childKeys.length+rootKeys.length+middle.view.order.length+middle.ends.size ≤ 6*vertices.length := by
  obtain ⟨middle,head,tail⟩ := split_checked r vertices E start final passed pending run
  have valid := after_valid r vertices E start middle passed head
  have support := (initialized_history_links E succ r vertices root closed rows allVertices passed
    (admitted_prefix r vertices E passed pending input) start middle initialized head).1
  exact ⟨middle,head,tail,valid,support,
    certificate_link_and_array_bound (graphAfterHistory E passed) r middle valid vertices allVertices support⟩

theorem certificate_and_adjacency_bound (E : α → α → Bool) (r : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (distinct : vertices.Nodup) (sparse : TreeSupport r c.tree) (succ pred : α → List α)
    (successor : ∀ u v, v ∈ succ u ↔ E u v = true) (predecessor : ∀ u v, u ∈ pred v ↔ E u v = true)
    (succUnique : ∀ u, (succ u).Nodup) (predUnique : ∀ v, (pred v).Nodup) :
    ∃ childKeys rootKeys,
      OrdinaryBFSChildFamilyStorage.DefaultOutside c.tree.children childKeys ∧
      OrdinaryBFSChildFamilyStorage.DefaultOutside c.tree.roots rootKeys ∧
      childKeys.length+rootKeys.length+c.view.order.length+c.ends.size+
        (outgoing vertices succ).length+(incoming vertices pred).length ≤
          6*vertices.length+2*(outgoing vertices succ).length := by
  obtain ⟨childKeys,rootKeys,children,roots,bound⟩ :=
    certificate_link_and_array_bound E r c valid vertices allVertices sparse
  obtain ⟨_,_,_,graph⟩ :=
    adjacency_entries E vertices succ pred allVertices distinct successor predecessor succUnique predUnique
  exact ⟨childKeys,rootKeys,children,roots,by omega⟩

end DynamicLexBFS.OrdinaryBFSCertificateCounts
