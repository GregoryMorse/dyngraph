module
public import AddressedDoubleReserve

@[expose] public section


set_option autoImplicit false

/-! The physical allocating branch reads its target, allocates two
addresses, and writes both children and the parent. No logical name or
clock occurs in this program. Its heap result simulates the actual
certificate fork, including all written data and ordered child links. -/
namespace DynamicLexBFS.AddressedForkProgram
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

def encodeChild (slots : State) : CertificateRecord.Child α → CertificateRecord.Child α
  | .cell slot => .cell (SparseNameResolve.resolve slots slot)
  | .done vertex time => .done vertex time

def fork (pool : SparseIntervalPool.State) (heap : Heap α) (target : Nat)
    (kind : History.Kind α) (time : Nat) (left right : CertificateRecord.Child α) :
    (SparseIntervalPool.State × Heap α) × Nat :=
  match heap target with
  | none => ((pool,heap),1)
  | some old =>
    let first := SparseIntervalPool.allocate pool
    let second := SparseIntervalPool.allocate first.state
    let firstHeap := CertificateHeap.write heap first.handle
      (some ⟨target,time,CertificateRecord.childData left⟩)
    let secondHeap := CertificateHeap.write firstHeap second.handle
      (some ⟨target,time,CertificateRecord.childData right⟩)
    let lastHeap := CertificateHeap.write secondHeap target
      (some ⟨old.parent,old.born,.branch kind time first.handle second.handle⟩)
    ((second.state,lastHeap),first.operations.length+second.operations.length+7)

theorem encoded_child (names slots : State) (logical physical time : Nat)
    (child : CertificateRecord.Child α) (hf : names.forward logical=some physical) :
    encodeNode names slots ⟨logical,time,CertificateRecord.childData child⟩=
      ⟨physical,time,CertificateRecord.childData (encodeChild slots child)⟩ := by
  cases child <;>
    simp only [encodeNode,encodeData,CertificateRecord.childData,encodeChild,
      SparseNameResolve.resolve,hf,Option.getD_some]

theorem projection (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) (logical physical : Nat) (old : Node α)
    (hf : names.forward logical=some physical) (hr : state.heap logical=some old)
    (kind : History.Kind α) (time : Nat) (left right : CertificateRecord.Child α) :
    (fork names.pool (image names slots state.heap) physical kind time
      (encodeChild slots left) (encodeChild slots right)).1=
      ((reserve (reserve names).1).1.pool,
        image (reserve (reserve names).1).1 slots
          (CertificateRecord.fork state logical kind time left right).1.heap) := by
  obtain ⟨firstStarts,hmfirst⟩ := reserve_model names live starts hm
  obtain ⟨secondStarts,hmsecond⟩ := reserve_model (reserve names).1
    ((reserve names).2::live) firstStarts hmfirst
  let final := (reserve (reserve names).1).1
  let pleft := (reserve names).2
  let pright := (reserve (reserve names).1).2
  have hlogical := (hm.logicalBounds logical physical hf).2
  have htarget : final.forward logical=some physical := by
    rw [AddressedDoubleReserve.old_forward names logical hlogical]
    exact hf
  have hleft : final.forward state.next=some pleft := by
    rw [←hc]
    exact AddressedDoubleReserve.first_forward names
  have hright : final.forward (state.next+1)=some pright := by
    rw [←hc]
    exact AddressedDoubleReserve.second_forward names
  have himage := AddressedDoubleReserve.image_twice_valid names slots live starts hm state shape hv he hc
  have hlookup := lookup names slots live starts hm state.heap logical physical hf
  rw [hr,Option.map_some] at hlookup
  have hparent := (CertificatePointerBound.stored_pointers state shape hv he logical old hr).1
  have hparentOld : SparseNameResolve.resolve final old.parent=SparseNameResolve.resolve names old.parent := by
    apply SparseNameResolve.reserve_twice_old
    omega
  have hleftNode := encoded_child final slots logical physical time left htarget
  have hrightNode := encoded_child final slots logical physical time right htarget
  have hbranch : encodeNode final slots
      ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩=
      ⟨(encodeNode names slots old).parent,old.born,.branch kind time pleft pright⟩ := by
    simp only [encodeNode,encodeData,hparentOld]
    simp only [SparseNameResolve.resolve,hleft,hright,Option.getD_some]
  let firstHeap := CertificateHeap.write state.heap state.next
    (some ⟨logical,time,CertificateRecord.childData left⟩)
  let secondHeap := CertificateHeap.write firstHeap (state.next+1)
    (some ⟨logical,time,CertificateRecord.childData right⟩)
  have hfirst := write_simulation final slots (pright::pleft::live) secondStarts hmsecond
    state.heap state.next pleft (some ⟨logical,time,CertificateRecord.childData left⟩) hleft
  have hsecond := write_simulation final slots (pright::pleft::live) secondStarts hmsecond
    firstHeap (state.next+1) pright (some ⟨logical,time,CertificateRecord.childData right⟩) hright
  have hlast := write_simulation final slots (pright::pleft::live) secondStarts hmsecond
    secondHeap logical physical
    (some ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩) htarget
  simp only [fork,hlookup,CertificateRecord.fork,hr]
  apply Prod.ext
  · rfl
  · change CertificateHeap.write
      (CertificateHeap.write
        (CertificateHeap.write (image names slots state.heap) pleft
          (some ⟨physical,time,CertificateRecord.childData (encodeChild slots left)⟩)) pright
        (some ⟨physical,time,CertificateRecord.childData (encodeChild slots right)⟩)) physical
      (some ⟨(encodeNode names slots old).parent,old.born,.branch kind time pleft pright⟩)=
        image final slots (CertificateHeap.write secondHeap logical
          (some ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩))
    rw [hlast,hsecond,hfirst,himage]
    simp only [Option.map_some,hleftNode,hrightNode,hbranch]

theorem selected_charge (pool : SparseIntervalPool.State) (heap : Heap α) (target : Nat)
    (kind : History.Kind α) (time : Nat) (left right : CertificateRecord.Child α) :
    (fork pool heap target kind time left right).2≤43 := by
  have hfirst := SparseIntervalPool.allocate_charge pool
  have hsecond := SparseIntervalPool.allocate_charge (SparseIntervalPool.allocate pool).state
  cases hr : heap target <;> simp only [fork,hr] <;> omega

end DynamicLexBFS.AddressedForkProgram
