module
public import OrdinaryBFSVirtualTreeStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The shared reparent primitive uses the same bounded tree
heaps before and after its prepare, attach, and set-level calls. The
ordered substeps account for both possible move orders. -/
namespace DynamicLexBFS.OrdinaryBFSReparentSpace
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

theorem remove_before_append (r v : α) (tree : VirtualTree.State α)
    (valid : VirtualTree.Model r tree) (sparse : TreeSupport r tree) (dummy : tree.parent v = some r)
    (vertices : List α) (allVertices : ∀ u, u ∈ vertices) :
    Fits (OwnedChildRelease.remove tree.children r v).1 tree.roots (4*vertices.length) := by
  let owners := OwnedChildOwners.writeParent tree.parent v none
  let roots := VirtualTree.rootParents r tree.rootEdge
  have after := release_supported tree.children tree.parent r v valid.children sparse.children dummy
  refine ⟨addresses owners vertices,addresses roots vertices,?_ ,supported_addresses _ _ _ allVertices sparse.roots,?_⟩
  · exact supported_addresses _ _ _ allVertices after
  · simp only [address_count]
    omega

def ReparentFits (r owner v : α) (tree : VirtualTree.State α) (n : Nat) : Prop :=
    let prepared := (VirtualPrepare.prepare r tree v).1
    let attached := (VirtualEdges.addEdge r prepared owner v).1
    let final := (VirtualReparent.reparent r tree owner v).1
    Fits prepared.children prepared.roots (4*n) ∧
      Fits attached.children attached.roots (4*n) ∧
      Fits final.children final.roots (4*n) ∧
      (∀ p, tree.parent v = some p → p ≠ r →
        Fits (OwnedChildLists.append tree.children r v).1 tree.roots (4*n+1)) ∧
      (owner ≠ r →
        Fits (OwnedChildRelease.remove prepared.children r v).1 prepared.roots (4*n))

theorem reparent_stages (r owner v : α) (tree : VirtualTree.State α)
    (valid : VirtualTree.Model r tree) (away : v ≠ r) (sparse : TreeSupport r tree)
    (vertices : List α) (allVertices : ∀ u, u ∈ vertices) :
    ReparentFits r owner v tree vertices.length := by
  let prepared := (VirtualPrepare.prepare r tree v).1
  let attached := (VirtualEdges.addEdge r prepared owner v).1
  have facts := (VirtualPrepare.correct_cost r tree v valid away).1
  have cut := prepare_supported r tree v valid away sparse
  have linked : TreeSupport r attached :=
    add_edge_supported r prepared owner v facts.valid cut facts.raw facts.dummy
  refine ⟨tree_address_bound r prepared vertices allVertices cut,
    tree_address_bound r attached vertices allVertices linked,
    tree_address_bound r _ vertices allVertices (reparent_supported r tree owner v valid away sparse),
    fun _ _ _ => detach_peak r tree v valid sparse vertices allVertices,?_⟩
  intro _
  exact remove_before_append r v prepared facts.valid cut facts.raw vertices allVertices

end DynamicLexBFS.OrdinaryBFSReparentSpace
