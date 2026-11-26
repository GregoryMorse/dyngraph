module
public import OrdinaryBFSPersistentRecords
public import OrdinaryBFSInsertionLifetime
public import OrdinaryBFSIndexedInitializationSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14. During the two adjacency writes the same certificate stays
resident. Count it jointly with both graph indexes at each write. -/
namespace DynamicLexBFS.OrdinaryBFSGraphEditRecords
open OrdinaryBFSGraphEdit OrdinaryBFSGraphHistory OrdinaryBFSInsertionLifetime OrdinaryBFSPersistentRecords
open OrdinaryBFSIndexedInitializationSpace OrdinaryBFSDeletionRepairSpace
variable {α : Type} [DecidableEq α]

def EditRecords (add : Bool) (s : Snapshot α) (x y : α) (n m : Nat) : Prop :=
  StoredRecords s n m ∧
    StoredRecords ⟨(writeForward add s.graph x y).1,s.cert⟩ n (m+1) ∧
    StoredRecords ⟨(edit add s.graph x y).1,s.cert⟩ n (m+1)

omit [DecidableEq α] in
theorem combine_certificate_graph (s : Snapshot α) (graph : GraphIndex α) (n m : Nat)
    (cert : CertificateRecords s n) (forward : TableFits graph.successor n m)
    (backward : TableFits graph.predecessor n m) : StoredRecords ⟨graph,s.cert⟩ n m := by
  obtain ⟨child,root,children,roots,tree⟩ := cert
  obtain ⟨f,fp,fl,fs,front,pairs⟩ := forward
  obtain ⟨b,bp,bl,bs,back,reversePairs⟩ := backward
  refine ⟨⟨f,fp⟩,⟨b,bp⟩,child,root,⟨fl,fs⟩,⟨bl,bs⟩,children,roots,?_⟩
  simp only [Keys.size]
  omega

theorem edit_records (add : Bool) (s : Snapshot α) (x y : α) (n m : Nat)
    (cert : CertificateRecords s n) (fit : EditFits add s.graph x y n m) : EditRecords add s x y n m := by
  obtain ⟨forward,backward,midForward,midBackward,afterForward,afterBackward⟩ := fit
  exact ⟨combine_certificate_graph s s.graph n m cert forward backward,
    combine_certificate_graph s _ n (m+1) cert midForward (widen_table _ _ _ _ (by omega) midBackward),
    combine_certificate_graph s _ n (m+1) cert afterForward afterBackward⟩

end DynamicLexBFS.OrdinaryBFSGraphEditRecords
