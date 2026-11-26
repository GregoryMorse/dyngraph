module
public import AddressedCertificateHeap
public import CertificateLivePointers

@[expose] public section


set_option autoImplicit false

/-! Releasing a removed node's association preserves the physical image
when no retained record refers to it. Certificate validity and the exact
current footprint discharge that premise. External indices and pending
local references must also be discharged before a whole program reuses
the address; this result covers the certificate records themselves. -/
namespace DynamicLexBFS.AddressedNameRelease
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

theorem encode_release (names slots : State) (physical erased : Nat) (node : Node α)
    (hr : names.reverse physical=some erased)
    (hb : node.parent≠erased ∧ CertificateLivePointers.ChildrenExclude erased node.data) :
    encodeNode (release names physical) slots node=encodeNode names slots node := by
  have hp := SparseNameResolve.release_other names physical erased node.parent hr hb.1
  cases hd : node.data with
  | cell _ => simp only [encodeNode,encodeData,hd,hp]
  | done _ _ => simp only [encodeNode,encodeData,hd,hp]
  | branch _ _ left right =>
    have hc : left≠erased ∧ right≠erased := by
      simpa only [CertificateLivePointers.ChildrenExclude,hd] using hb.2
    have hl := SparseNameResolve.release_other names physical erased left hr hc.1
    have hright := SparseNameResolve.release_other names physical erased right hr hc.2
    simp only [encodeNode,encodeData,hd,hp,hl,hright]

theorem image_release (names slots : State) (physical erased : Nat) (heap : Heap α)
    (hr : names.reverse physical=some erased) (hf : heap erased=none)
    (hb : ∀ key node,heap key=some node →
      node.parent≠erased ∧ CertificateLivePointers.ChildrenExclude erased node.data) :
    image (release names physical) slots heap=image names slots heap := by
  funext address
  by_cases ha : address=physical
  · subst address
    simp only [image,release,SparseIntervalPool.set,ite_eq_left,hr,hf,Option.map_none]
  · have hreverse : (release names physical).reverse address=names.reverse address := by
      simp only [release,SparseIntervalPool.set,ite_eq_right ha]
    change (match (release names physical).reverse address with
      | none => none
      | some logical => (heap logical).map (encodeNode (release names physical) slots))=
      (match names.reverse address with
      | none => none
      | some logical => (heap logical).map (encodeNode names slots))
    rw [hreverse]
    cases hlogical : names.reverse address with
    | none => rfl
    | some logical =>
      change (heap logical).map (encodeNode (release names physical) slots)=
        (heap logical).map (encodeNode names slots)
      cases hn : heap logical with
      | none => rfl
      | some node => exact congrArg Option.some (encode_release names slots physical erased node
          hr (hb logical node hn))

theorem image_release_valid (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (physical erased : Nat) (hr : names.reverse physical=some erased)
    (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (ha : erased∉handles shape) :
    image (release names physical) slots state.heap=image names slots state.heap := by
  have hf := (hm.inverse erased physical).mpr hr
  have hz : erased≠0 := by
    have hb := (hm.logicalBounds erased physical hf).1
    omega
  have hremoved := CertificateLivePointers.removed_unreferenced state shape hv he erased hz ha
  exact image_release names slots physical erased state.heap hr hremoved.1 hremoved.2

end DynamicLexBFS.AddressedNameRelease
