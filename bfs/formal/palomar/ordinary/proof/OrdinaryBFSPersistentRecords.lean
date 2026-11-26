module
public import OrdinaryBFSDeletionRepairSpace
public import OrdinaryBFSGraphHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The retained certificate fits a linear record budget at
each history cut. Both numbering directions are charged separately.
The two graph indexes add two link records per arc, two membership
records per arc, and their row headers and counts. -/
namespace DynamicLexBFS.OrdinaryBFSPersistentRecords
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory OrdinaryBFSAdjacencyStorage
open OrdinaryBFSDeletionRepairSpace OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

def CertificateRecords (s : Snapshot α) (n : Nat) : Prop :=
  ∃ (child root : List (OwnedChildLists.Address α)),
    DefaultOutside s.cert.tree.children child ∧ DefaultOutside s.cert.tree.roots root ∧
    child.length+root.length+2*s.cert.view.order.length+s.cert.ends.size+5*n ≤ 12*n

def StoredRecords (s : Snapshot α) (n m : Nat) : Prop :=
  ∃ (forward backward : Keys α) (child root : List (OwnedChildLists.Address α)),
    Covers s.graph.successor forward ∧ Covers s.graph.predecessor backward ∧
    DefaultOutside s.cert.tree.children child ∧ DefaultOutside s.cert.tree.roots root ∧
    forward.size+backward.size+child.length+root.length+2*s.cert.view.order.length+s.cert.ends.size+7*n ≤ 16*n+4*m

theorem persistent_records (E : α → α → Bool) (r : α) (s : Snapshot α) (valid : Maintains E r s)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    CertificateRecords s vertices.length ∧
      StoredRecords s vertices.length (outgoing vertices (rowsOf s.graph.successor)).length := by
  obtain ⟨forward,backward,child,root,children,roots,cert⟩ := persistent_fit E r vertices all unique s valid
  have numbered := valid.valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => all v)
  obtain ⟨f,fp,fl,fs,fBound,fpBound⟩ := forward
  obtain ⟨b,bp,bl,bs,bBound,bpBound⟩ := backward
  exact ⟨⟨child,root,children,roots,by omega⟩,
    ⟨⟨f,fp⟩,⟨b,bp⟩,child,root,⟨fl,fs⟩,⟨bl,bs⟩,children,roots,by simp only [Keys.size]; omega⟩⟩

end DynamicLexBFS.OrdinaryBFSPersistentRecords
