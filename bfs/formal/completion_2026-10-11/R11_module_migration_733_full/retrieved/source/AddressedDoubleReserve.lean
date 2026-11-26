module
public import AddressedNameExtend

@[expose] public section


set_option autoImplicit false

/-! Two actual reservations preserve the old heap image. The clock and
association tables used here are proof annotations; physical allocation
uses only the interval pool. Freshness and reference bounds are obtained
from the actual certificate invariants in the final statement. -/
namespace DynamicLexBFS.AddressedDoubleReserve
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

theorem children_monotone (first second : Nat) (data : Data α)
    (hl : first≤second) (hb : CertificatePointerBound.ChildrenBelow first data) :
    CertificatePointerBound.ChildrenBelow second data := by
  cases data with
  | cell _ => trivial
  | done _ _ => trivial
  | branch _ _ left right =>
    change left<first ∧ right<first at hb
    change left<second ∧ right<second
    omega

theorem old_forward (names : State) (logical : Nat) (hb : logical<names.next) :
    (reserve (reserve names).1).1.forward logical=names.forward logical := by
  have hfirst : logical≠names.next := by omega
  have hsecond : logical≠names.next+1 := by omega
  simp only [reserve,SparseIntervalPool.set,ite_eq_right hsecond,ite_eq_right hfirst]

theorem first_forward (names : State) :
    (reserve (reserve names).1).1.forward names.next=some (reserve names).2 := by
  have he : names.next≠(reserve names).1.next := by
    change names.next≠names.next+1
    omega
  change SparseIntervalPool.set (reserve names).1.forward (reserve names).1.next
    (some (reserve (reserve names).1).2) names.next=some (reserve names).2
  rw [SparseIntervalPool.set,ite_eq_right he]
  exact (SparseNameRelease.reserve_mapping names).1

theorem second_forward (names : State) :
    (reserve (reserve names).1).1.forward (names.next+1)=
      some (reserve (reserve names).1).2 := by
  exact (SparseNameRelease.reserve_mapping (reserve names).1).1

theorem image_twice (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (heap : Heap α)
    (hf : heap names.next=none) (hs : heap (names.next+1)=none)
    (hb : ∀ logical node,heap logical=some node →
      node.parent<names.next ∧ CertificatePointerBound.ChildrenBelow names.next node.data) :
    image (reserve (reserve names).1).1 slots heap=image names slots heap := by
  obtain ⟨firstStarts,hmfirst⟩ := reserve_model names live starts hm
  have hfirst := AddressedNameExtend.image_reserve names slots live starts hm heap hf hb
  have hsecond := AddressedNameExtend.image_reserve (reserve names).1 slots
    ((reserve names).2::live) firstStarts hmfirst heap hs (by
      intro logical node hn
      have hnode := hb logical node hn
      change node.parent<names.next+1 ∧
        CertificatePointerBound.ChildrenBelow (names.next+1) node.data
      exact ⟨by omega,children_monotone _ _ _ (by omega) hnode.2⟩)
  exact hsecond.trans hfirst

theorem image_twice_valid (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) :
    image (reserve (reserve names).1).1 slots state.heap=image names slots state.heap := by
  apply image_twice names slots live starts hm state.heap
  · rw [hc]
    exact hv.allocated state.next (Nat.le_refl _)
  · rw [hc]
    exact hv.allocated (state.next+1) (by omega)
  · intro logical node hn
    rw [hc]
    exact CertificatePointerBound.stored_pointers state shape hv he logical node hn

end DynamicLexBFS.AddressedDoubleReserve
