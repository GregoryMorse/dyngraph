module
public import PaperWholeSpaceOwned

@[expose] public section

/-! Whole-call D4 supporting proofs: finite owned records and actual indexed
field access. There is no independent header allocation at an inactive slot.
These are necessary ownership facts, not a space acceptance root. -/
namespace DynamicLexBFS.PaperWholeSpaceOwnedRead
open History Completion CertificateHeap PaperWholeSpaceOwned

theorem state_ext {a b : State} (hn : a.nodes=b.nodes) (hv : a.vertices=b.vertices)
    (hc : a.cell=b.cell) (hf : a.first=b.first) (hl : a.last=b.last) : a=b := by
  cases a;cases b;cases hn;cases hv;cases hc;cases hf;cases hl;rfl

theorem node_exact (V : List Nat) (source : LeafMachine.State Nat) (i : Nat) :
    node (pack V source) i=source.base.certificate.heap i := by
  change ((source.base.certificate.heap i).map (packNode source)).map NodeBlock.payload=source.base.certificate.heap i
  cases source.base.certificate.heap i <;> rfl

theorem vertex_next (V : List Nat) (source : LeafMachine.State Nat) (v : Nat) (member : v∈V) :
    memberNext (pack V source) (.inr v)=some (source.base.partition.members.links.next (.inr v)) := by
  change (if v∈V then some (packVertex source v) else none).map VertexBlock.next=_
  rw [ite_eq_left member];rfl

theorem vertex_prev (V : List Nat) (source : LeafMachine.State Nat) (v : Nat) (member : v∈V) :
    memberPrev (pack V source) (.inr v)=some (source.base.partition.members.links.prev (.inr v)) := by
  change (if v∈V then some (packVertex source v) else none).map VertexBlock.prev=_
  rw [ite_eq_left member];rfl

theorem owner_exact (V : List Nat) (source : LeafMachine.State Nat)
    (support : ∀ v c,source.base.partition.members.owner v=some c → v∈V) (v : Nat) :
    owner (pack V source) v=source.base.partition.members.owner v := by
  change (if v∈V then some (packVertex source v) else none).bind VertexBlock.owner=_
  by_cases member : v∈V
  · rw [ite_eq_left member];rfl
  · rw [ite_eq_right member]
    change none=source.base.partition.members.owner v
    cases found : source.base.partition.members.owner v with
    | none => rfl
    | some c => exact False.elim (member (support v c found))

theorem done_exact (V : List Nat) (source : LeafMachine.State Nat)
    (support : ∀ v i,source.done v=some i → v∈V) (v : Nat) : done (pack V source) v=source.done v := by
  change (if v∈V then some (packVertex source v) else none).bind VertexBlock.done=_
  by_cases member : v∈V
  · rw [ite_eq_left member];rfl
  · rw [ite_eq_right member]
    change none=source.done v
    cases found : source.done v with
    | none => rfl
    | some i => exact False.elim (member (support v i found))

theorem header_exact (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c i : Nat) (found : source.base.cellNode c=some i) :
    cellHeader (pack V source) c=some (header source c) := by
  have entry:=(model.cellMap c i).mp found
  obtain ⟨ctx,same⟩:=CertificateCellMap.row_context shape c i entry
  have represented:=model.certificate.stored
  rw [same] at represented
  have stored:=CertificateContext.rep_at source.base.certificate.heap 0 0 ctx (.cell i c) represented
  change source.base.certificate.heap i=some ⟨(CertificateContext.boundary ctx 0 0).1,
    (CertificateContext.boundary ctx 0 0).2,.cell c⟩ at stored
  change (source.base.cellNode c).bind (fun j =>
    ((source.base.certificate.heap j).map (packNode source)).bind NodeBlock.header)=_
  rw [found]
  change ((source.base.certificate.heap i).map (packNode source)).bind NodeBlock.header=_
  rw [stored];rfl

theorem slot_header (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c : Nat) (member : c∈slots shape) : cellHeader (pack V source) c=some (header source c) := by
  obtain ⟨i,_,found,_⟩:=CertificateCellMap.lookup_context source.base.cellNode shape c model.cellMap member
  exact header_exact V source cells order shape model c i found

theorem cell_next (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c : Nat) (member : c∈slots shape) :
    memberNext (pack V source) (.inl c)=some (source.base.partition.members.links.next (.inl c)) := by
  change (cellHeader (pack V source) c).map Header.nextMember=_
  rw [slot_header V source cells order shape model c member];rfl

theorem cell_prev (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c : Nat) (member : c∈slots shape) :
    memberPrev (pack V source) (.inl c)=some (source.base.partition.members.links.prev (.inl c)) := by
  change (cellHeader (pack V source) c).map Header.prevMember=_
  rw [slot_header V source cells order shape model c member];rfl

theorem outer_next (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c : Nat) (live : c=0 ∨ c∈order) : outerNext (pack V source) c=some (source.base.partition.outer.next c) := by
  by_cases zero : c=0
  · subst c;rw [outerNext,ite_eq_left rfl];rfl
  · have member:=model.active c (live.resolve_left zero)
    rw [outerNext,ite_eq_right zero,slot_header V source cells order shape model c member];rfl

theorem outer_prev (V : List Nat) (source : LeafMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (model : CertificateMachine.Model source.base cells order shape)
    (c : Nat) (live : c=0 ∨ c∈order) : outerPrev (pack V source) c=some (source.base.partition.outer.prev c) := by
  by_cases zero : c=0
  · subst c;rw [outerPrev,ite_eq_left rfl];rfl
  · have member:=model.active c (live.resolve_left zero)
    rw [outerPrev,ite_eq_right zero,slot_header V source cells order shape model c member];rfl

theorem node_keys (V : List Nat) (source : LeafMachine.State Nat) :
    nodeKeys source.base.certificate.next (pack V source)=CertificateFootprint.allocated source.base.certificate := by
  unfold nodeKeys CertificateFootprint.allocated
  apply List.filter_congr
  intro i _
  change ((source.base.certificate.heap i).map (packNode source)).isSome=(source.base.certificate.heap i).isSome
  cases source.base.certificate.heap i <;> rfl

theorem vertex_keys (V : List Nat) (source : LeafMachine.State Nat) : vertexKeys V (pack V source)=V := by
  unfold vertexKeys
  apply List.filter_eq_self.mpr
  intro v member
  change (if v∈V then some (packVertex source v) else none).isSome=true
  rw [ite_eq_left member];rfl

theorem cell_keys (V : List Nat) (source : LeafMachine.State Nat) :
    cellKeys source.base.nextSlot (pack V source)=PaperCertificateSpaceModel.cellKeys source := rfl

theorem finite (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V order source) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    (∀ i,source.machine.base.certificate.next≤i → (pack V source.machine).nodes i=none) ∧
      (∀ v,v∉V → (pack V source.machine).vertices v=none) ∧
      (∀ c,source.machine.base.nextSlot≤c → (pack V source.machine).cell c=none) := by
  have resident:=PaperCertificateSpaceResident.bound E r V order source model root unique closed
  obtain ⟨_,_,_,hm,_,_⟩:=resident.payloads
  refine ⟨?_,?_,?_⟩
  · intro i outside
    change (source.machine.base.certificate.heap i).map (packNode source.machine)=none
    rw [hm.certificate.allocated i outside];rfl
  · intro v outside
    change (if v∈V then some (packVertex source.machine v) else none)=none
    rw [ite_eq_right outside]
  · intro c outside
    change source.machine.base.cellNode c=none
    cases found : source.machine.base.cellNode c with
    | none => rfl
    | some i => have inside:=resident.cell_support c i found;omega

theorem word_bound (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V order source) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    words source.machine.base.certificate.next source.machine.base.nextSlot V (pack V source.machine)≤
      128*PaperTimeClausesModel.graphSize E V+256 := by
  have nodes:=PaperCertificatePeakBound.model_bound E r V order source model root unique closed
  obtain ⟨cells,slots,shape,hm,_,_⟩:=model.machine.2
  have counts:=PaperCertificateSpaceResident.cell_count source.machine cells slots shape hm
  have vertexBound : V.length≤PaperTimeClausesModel.graphSize E V:=by unfold PaperTimeClausesModel.graphSize;omega
  have a:=PaperCertificateSpaceCounts.index_bound (CertificateFootprint.allocated source.machine.base.certificate).length
  have b:=PaperCertificateSpaceCounts.index_bound (PaperCertificateSpaceModel.cellKeys source.machine).length
  have c:=PaperCertificateSpaceCounts.index_bound V.length
  unfold words
  dsimp only
  rw [node_keys,vertex_keys,cell_keys]
  omega

end DynamicLexBFS.PaperWholeSpaceOwnedRead
