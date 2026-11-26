module
public import CertificateFootprint

@[expose] public section


set_option autoImplicit false

/-! Pointer bounds come from the represented certificate itself. These
are the stored-field premises needed to preserve the addressed image
when the name annotation is extended; they are not an additional forest
or caller-supplied output invariant. Scalar word bounds are separate. -/
namespace DynamicLexBFS.CertificatePointerBound
open CertificateHeap
variable {α : Type}

def ChildrenBelow (limit : Nat) : Data α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ _ left right => left<limit ∧ right<limit

theorem represented_children (heap : Heap α) (parent born limit : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) (hb : ∀ i∈handles shape,i<limit)
    (i : Nat) (node : Node α) (hi : i∈handles shape) (hn : heap i=some node) :
    ChildrenBelow limit node.data := by
  induction shape generalizing parent born with
  | cell key slot =>
    have hk : i=key := List.mem_singleton.mp hi
    subst i
    have he : node=⟨parent,born,.cell slot⟩ := Option.some.inj (hn.symm.trans hr)
    rw [he]
    exact True.intro
  | done key vertex time =>
    have hk : i=key := List.mem_singleton.mp hi
    subst i
    have he : node=⟨parent,born,.done vertex time⟩ := Option.some.inj (hn.symm.trans hr)
    rw [he]
    exact True.intro
  | branch key kind time left right ihl ihr =>
    rcases List.mem_cons.mp hi with hk | hsub
    · subst i
      have he : node=⟨parent,born,.branch kind time (root left) (root right)⟩ :=
        Option.some.inj (hn.symm.trans hr.1)
      rw [he]
      change root left<limit ∧ root right<limit
      constructor
      · apply hb
        exact List.mem_cons_of_mem key (List.mem_append_left _ (root_member left))
      · apply hb
        exact List.mem_cons_of_mem key (List.mem_append_right _ (root_member right))
    · rcases List.mem_append.mp hsub with hl | hright
      · exact ihl key time hr.2.1
          (fun j hj => hb j (List.mem_cons_of_mem key (List.mem_append_left _ hj))) hl
      · exact ihr key time hr.2.2
          (fun j hj => hb j (List.mem_cons_of_mem key (List.mem_append_right _ hj))) hright

theorem stored_pointers (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (i : Nat) (node : Node α) (hn : state.heap i=some node) :
    node.parent<state.next ∧ ChildrenBelow state.next node.data := by
  have hi : i∈handles shape := (he i).mp (by rw [hn]; rfl)
  have hp := CertificateFootprint.stored_parent_before state shape hv he i node hn
  have hb := hv.bounded i hi
  exact ⟨by omega,represented_children state.heap 0 0 state.next shape hv.stored hv.bounded i node hi hn⟩

end DynamicLexBFS.CertificatePointerBound
