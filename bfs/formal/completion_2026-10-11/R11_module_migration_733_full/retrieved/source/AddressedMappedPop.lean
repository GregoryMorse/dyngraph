module
public import AddressedRecordedChildren
public import AddressedCertificateMaps

@[expose] public section


set_option autoImplicit false

/-! The physical pop-record operation composes node recording with both
maintained certificate indices. New handles are read from the rewritten
node, including the singleton case; they are never computed from a
logical counter. The partition pop and its empty-cell test remain in
the enclosing procedure's address-refinement obligation. -/
namespace DynamicLexBFS.AddressedMappedPop
open CertificateHeap SparseNameBindings AddressedCertificateHeap AddressedCertificateMaps
variable {α : Type}

structure Stores (α : Type) where
  pool : SparseIntervalPool.State
  heap : Heap α
  cell : CertificateCellMap.Map
  done : CertificateLeafMap.Map α

theorem stores_ext (first second : Stores α) (hp : first.pool=second.pool)
    (hh : first.heap=second.heap) (hc : first.cell=second.cell) (hd : first.done=second.done) : first=second := by
  cases first
  cases second
  cases hp
  cases hh
  cases hc
  cases hd
  rfl

def imageState (names slots : State) (state : CertificateRecord.State α)
    (cell : CertificateCellMap.Map) (done : CertificateLeafMap.Map α) : Stores α :=
  ⟨names.pool,image names slots state.heap,cellImage names slots cell,doneImage names done⟩

def run [DecidableEq α] (state : Stores α) (target source : Nat) (vertex : α) (time : Nat)
    (empty : Bool) : Stores α × Nat :=
  let recorded := AddressedPopRecord.record state.pool state.heap target source vertex time empty
  let chosen := AddressedRecordedChildren.choices recorded.1.2 target empty
  (⟨recorded.1.1,recorded.1.2,CertificateCellMap.put state.cell source chosen.cell,
    CertificateLeafMap.put state.done vertex chosen.done⟩,recorded.2+chosen.charge+2)

theorem projection [DecidableEq α] (names slots : State) (live starts cellLive cellStarts : List Nat)
    (hm : Model names live starts) (hs : Model slots cellLive cellStarts)
    (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) (cell : CertificateCellMap.Map) (done : CertificateLeafMap.Map α)
    (hcell : CertificateCellMap.Rep cell shape) (hdone : CertificateLeafMap.Rep done shape)
    (logical physical source physicalSource : Nat) (old : Node α)
    (hf : names.forward logical=some physical) (hsource : slots.forward source=some physicalSource)
    (hr : state.heap logical=some old) (vertex : α) (time : Nat) (empty : Bool) :
    (run (imageState names slots state cell done) physical physicalSource vertex time empty).1=
      imageState (AddressedPopRecord.afterNames names empty) slots
        (CertificatePop.record state logical source vertex time empty).1
        (CertificateCellMap.popMap cell source state.next empty)
        (CertificateLeafMap.put done vertex (CertificateLeafMap.poppedHandle logical state.next empty)) := by
  have hsourceResolve : SparseNameResolve.resolve slots source=physicalSource := by
    simp only [SparseNameResolve.resolve,hsource,Option.getD_some]
  have hrecord := AddressedPopRecord.projection names slots live starts hm state shape hv he hc
    logical physical source old hf hr vertex time empty
  rw [hsourceResolve] at hrecord
  have hlookup := lookup names slots live starts hm state.heap logical physical hf
  rw [hr,Option.map_some] at hlookup
  have hchoices := AddressedRecordedChildren.record_choices names.pool (image names slots state.heap)
    physical physicalSource (encodeNode names slots old) hlookup vertex time empty
  apply stores_ext
  · exact congrArg Prod.fst hrecord
  · exact congrArg Prod.snd hrecord
  · change CertificateCellMap.put (cellImage names slots cell) physicalSource
      (AddressedRecordedChildren.choices
        (AddressedPopRecord.record names.pool (image names slots state.heap) physical physicalSource vertex time empty).1.2
        physical empty).cell=
      cellImage (AddressedPopRecord.afterNames names empty) slots
        (CertificateCellMap.popMap cell source state.next empty)
    rw [hchoices]
    cases empty with
    | true =>
      exact (cell_write names slots cellLive cellStarts hs cell source physicalSource none hsource).symm
    | false =>
      let final := (reserve (reserve names).1).1
      have hright : final.forward (state.next+1)=some (reserve (reserve names).1).2 := by
        rw [←hc]
        exact AddressedDoubleReserve.second_forward names
      have hrightResolve : SparseNameResolve.resolve final (state.next+1)=(reserve (reserve names).1).2 := by
        simp only [SparseNameResolve.resolve,hright,Option.getD_some]
      have hwrite := cell_write final slots cellLive cellStarts hs cell source physicalSource (some (state.next+1)) hsource
      rw [cell_extend_valid names slots state shape hv hc cell hcell] at hwrite
      simp only [Option.map_some] at hwrite
      rw [hrightResolve] at hwrite
      change CertificateCellMap.put (cellImage names slots cell) physicalSource
        (some (reserve (reserve names).1).2)=
        cellImage final slots (CertificateCellMap.put cell source (some (state.next+1)))
      exact hwrite.symm
  · change CertificateLeafMap.put (doneImage names done) vertex
      (AddressedRecordedChildren.choices
        (AddressedPopRecord.record names.pool (image names slots state.heap) physical physicalSource vertex time empty).1.2
        physical empty).done=
      doneImage (AddressedPopRecord.afterNames names empty)
        (CertificateLeafMap.put done vertex (CertificateLeafMap.poppedHandle logical state.next empty))
    rw [hchoices]
    cases empty with
    | true => exact (done_write names done vertex logical physical hf).symm
    | false =>
      let final := (reserve (reserve names).1).1
      have hleft : final.forward state.next=some (reserve names).2 := by
        rw [←hc]
        exact AddressedDoubleReserve.first_forward names
      have hwrite := done_write final done vertex state.next (reserve names).2 hleft
      rw [done_extend_valid names state shape hv hc done hdone] at hwrite
      exact hwrite.symm

theorem selected_charge [DecidableEq α] (state : Stores α) (target source : Nat) (vertex : α)
    (time : Nat) (empty : Bool) : (run state target source vertex time empty).2≤49 := by
  have hr := AddressedPopRecord.selected_charge state.pool state.heap target source vertex time empty
  have hc := AddressedRecordedChildren.selected_charge
    (AddressedPopRecord.record state.pool state.heap target source vertex time empty).1.2 target empty
  change (AddressedPopRecord.record state.pool state.heap target source vertex time empty).2+
    (AddressedRecordedChildren.choices
      (AddressedPopRecord.record state.pool state.heap target source vertex time empty).1.2 target empty).charge+2≤49
  omega

def pop [DecidableEq α] (state : Stores α) (source : Nat) (vertex : α) (time : Nat) (empty : Bool) : Stores α × Nat :=
  let target := (state.cell source).getD 0
  let out := run state target source vertex time empty
  (out.1,out.2+1)

theorem pop_projection [DecidableEq α] (names slots : State) (live starts cellLive cellStarts : List Nat)
    (hm : Model names live starts) (hs : Model slots cellLive cellStarts)
    (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) (cell : CertificateCellMap.Map) (done : CertificateLeafMap.Map α)
    (hcell : CertificateCellMap.Rep cell shape) (hdone : CertificateLeafMap.Rep done shape)
    (logical physical source physicalSource : Nat) (old : Node α)
    (hf : names.forward logical=some physical) (hsource : slots.forward source=some physicalSource)
    (htarget : cell source=some logical) (hr : state.heap logical=some old)
    (vertex : α) (time : Nat) (empty : Bool) :
    (pop (imageState names slots state cell done) physicalSource vertex time empty).1=
      imageState (AddressedPopRecord.afterNames names empty) slots
        (CertificatePop.record state logical source vertex time empty).1
        (CertificateCellMap.popMap cell source state.next empty)
        (CertificateLeafMap.put done vertex (CertificateLeafMap.poppedHandle logical state.next empty)) := by
  have hlookup := cell_lookup names slots cellLive cellStarts hs cell source physicalSource hsource
  rw [htarget,Option.map_some,SparseNameResolve.resolve,hf,Option.getD_some] at hlookup
  have ht : ((imageState names slots state cell done).cell physicalSource).getD 0=physical := by
    simp only [imageState,hlookup,Option.getD_some]
  change (run (imageState names slots state cell done)
    (((imageState names slots state cell done).cell physicalSource).getD 0)
    physicalSource vertex time empty).1=_
  rw [ht]
  exact projection names slots live starts cellLive cellStarts hm hs state shape hv he hc cell done hcell hdone
    logical physical source physicalSource old hf hsource hr vertex time empty

theorem selected_pop_charge [DecidableEq α] (state : Stores α) (source : Nat) (vertex : α)
    (time : Nat) (empty : Bool) : (pop state source vertex time empty).2≤50 := by
  have hc := selected_charge state ((state.cell source).getD 0) source vertex time empty
  change (run state ((state.cell source).getD 0) source vertex time empty).2+1≤50
  omega

end DynamicLexBFS.AddressedMappedPop
