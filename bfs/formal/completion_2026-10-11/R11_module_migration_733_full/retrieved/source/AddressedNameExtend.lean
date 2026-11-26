module
public import AddressedCertificateHeap
public import CertificatePointerBound

@[expose] public section


set_option autoImplicit false

/-! Reserving a fresh logical name through the actual allocator does
not move existing node records or change their pointer interpretations.
The required stored-reference and fresh-name premises are instantiated
from the actual certificate validity and exact-footprint invariants. -/
namespace DynamicLexBFS.AddressedNameExtend
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

theorem encode_reserve (names slots : State) (node : Node α)
    (hb : node.parent<names.next ∧ CertificatePointerBound.ChildrenBelow names.next node.data) :
    encodeNode (reserve names).1 slots node=encodeNode names slots node := by
  have hp := SparseNameResolve.reserve_old names node.parent hb.1
  cases hd : node.data with
  | cell slot => simp only [encodeNode,encodeData,hd,hp]
  | done vertex time => simp only [encodeNode,encodeData,hd,hp]
  | branch kind time left right =>
    have hc : left<names.next ∧ right<names.next := by
      simpa only [CertificatePointerBound.ChildrenBelow,hd] using hb.2
    have hl := SparseNameResolve.reserve_old names left hc.1
    have hr := SparseNameResolve.reserve_old names right hc.2
    simp only [encodeNode,encodeData,hd,hp,hl,hr]

theorem image_reserve (names slots : State) (live starts : List Nat) (hm : Model names live starts)
    (heap : Heap α) (hf : heap names.next=none)
    (hb : ∀ logical node,heap logical=some node →
      node.parent<names.next ∧ CertificatePointerBound.ChildrenBelow names.next node.data) :
    image (reserve names).1 slots heap=image names slots heap := by
  funext physical
  by_cases hp : physical=(reserve names).2
  · subst physical
    have hnew := (SparseNameRelease.reserve_mapping names).2
    have hold := allocated_unbound names live starts hm
    change names.reverse (reserve names).2=none at hold
    simp only [image,hnew,hold,hf,Option.map_none]
  · have hp' : physical≠(SparseIntervalPool.allocate names.pool).handle := hp
    have hr : (reserve names).1.reverse physical=names.reverse physical := by
      simp only [reserve,SparseIntervalPool.set,ite_eq_right hp']
    change (match (reserve names).1.reverse physical with
      | none => none
      | some logical => (heap logical).map (encodeNode (reserve names).1 slots))=
      (match names.reverse physical with
      | none => none
      | some logical => (heap logical).map (encodeNode names slots))
    rw [hr]
    cases hl : names.reverse physical with
    | none => rfl
    | some logical =>
      change (heap logical).map (encodeNode (reserve names).1 slots)=
        (heap logical).map (encodeNode names slots)
      cases hn : heap logical with
      | none => rfl
      | some node => exact congrArg Option.some (encode_reserve names slots node (hb logical node hn))

theorem image_reserve_valid (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) :
    image (reserve names).1 slots state.heap=image names slots state.heap := by
  apply image_reserve names slots live starts hm state.heap
  · rw [hc]
    exact hv.allocated state.next (Nat.le_refl _)
  · intro logical node hn
    rw [hc]
    exact CertificatePointerBound.stored_pointers state shape hv he logical node hn

end DynamicLexBFS.AddressedNameExtend
