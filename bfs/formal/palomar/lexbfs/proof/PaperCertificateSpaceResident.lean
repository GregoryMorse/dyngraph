module
public import PaperCertificateSpaceCounts

@[expose] public section

/-! D4: actual owner/done/cell maps have no additional occupied keys.
Leaf payloads contain exactly the registered vertices. The record layout
and its standard dictionary overhead are bounded from those conclusions. -/
namespace DynamicLexBFS.PaperCertificateSpaceResident
open History Completion CertificateHeap PaperCertificateSpaceModel PaperCertificateSpaceCounts

theorem cell_count (state : LeafMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state.base cells order shape) :
    (cellKeys state).length≤(CertificateFootprint.allocated state.base.certificate).length := by
  have unique : (cellKeys state).Nodup:=List.nodup_range.filter _
  have sub : cellKeys state ⊆ slots shape:=by
    intro c member
    have hit:=(List.mem_filter.mp member).2
    cases found : state.base.cellNode c with
    | none => simp only [found,Option.isSome_none,Bool.false_eq_true] at hit
    | some i =>
      have entry:=(model.cellMap c i).mp found
      have key : c∈(CertificateCellMap.rows shape).map Prod.fst:=List.mem_map.mpr ⟨(c,i),entry,rfl⟩
      simpa only [CertificateCellMap.rows_slots] using key
  have first:=unique.length_le_of_subset sub
  have second:=slots_nodes shape
  have count:=(CertificateFootprint.allocated_perm state.base.certificate shape model.certificate model.footprint).length_eq
  omega

theorem layout_bound (E : Nat → Nat → Bool) (V : List Nat) (state : LeafMachine.State Nat)
    (nodes : (CertificateFootprint.allocated state.base.certificate).length≤2*PaperTimeClausesModel.graphSize E V+3)
    (cells : (cellKeys state).length≤(CertificateFootprint.allocated state.base.certificate).length) :
    words V state≤64*PaperTimeClausesModel.graphSize E V+128 := by
  have owners : (ownerKeys V state).length≤V.length:=List.length_filter_le _ _
  have done : (doneKeys V state).length≤V.length:=List.length_filter_le _ _
  have vertexBound : V.length≤PaperTimeClausesModel.graphSize E V:=by unfold PaperTimeClausesModel.graphSize;omega
  have a:=index_bound (CertificateFootprint.allocated state.base.certificate).length
  have b:=index_bound (cellKeys state).length
  have c:=index_bound (ownerKeys V state).length
  have d:=index_bound (doneKeys V state).length
  have e:=index_bound V.length
  unfold words
  dsimp only
  omega

theorem bound (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (state : OrderCore.State Nat)
    (model : OrderCore.Model E r V order state) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    Resident E V state.machine := by
  obtain ⟨cells,slots,shape,hm,he,hd⟩:=model.machine.2
  have payloads : (vertices (interpret cells shape)).Perm V:=
    he.vertices.trans ((run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V root))
  have nodeBound:=PaperCertificatePeakBound.model_bound E r V order state model root unique closed
  refine ⟨?_,?_,?_,⟨cells,slots,shape,hm,hd,payloads⟩,nodeBound,layout_bound E V state.machine nodeBound (cell_count state.machine cells slots shape hm)⟩
  · intro v c found
    have member:=(hm.partition.members.1 v c).mp found
    have nonempty : cells c≠[]:=by intro empty;rw [empty] at member;cases member
    have live:=(hm.partition.live c).mp nonempty
    exact payloads.subset (BoundaryParent.slot_vertices cells shape c v (hm.active c live) member)
  · intro v i found
    exact payloads.subset (CertificateLeafMap.row_vertex cells shape v i ((hd v i).mp found))
  · intro c i found
    have entry:=(hm.cellMap c i).mp found
    have key : c∈(CertificateCellMap.rows shape).map Prod.fst:=List.mem_map.mpr ⟨(c,i),entry,rfl⟩
    rw [CertificateCellMap.rows_slots] at key
    exact hm.slotBound c key

end DynamicLexBFS.PaperCertificateSpaceResident
