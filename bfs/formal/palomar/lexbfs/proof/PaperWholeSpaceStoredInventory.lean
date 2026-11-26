module
public import PaperWholeSpaceStoredAdvance
public import PaperWholeSpacePopMember
public import PaperWholeSpaceRefineInventory

@[expose] public section

set_option maxRecDepth 2048

/-! S04.space / LEX:complexity:certificate_space. Lift the partition
inventory to the actual stored advance. The two graph banks are read-only
during this step. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open History CertificateHeap PaperBankProgram PaperStoredSearchRead PaperHashBuckets PaperLinearCursor
open PaperWholeSpaceMemberInventory

theorem banks_wellFormed {width : Nat} {α : Type} (program : Program width α) (records : Records)
    (cursors : Cursors) (wf : ∀ b, PaperHashHistory.WellFormed width (records b)) :
    ∀ b, PaperHashHistory.WellFormed width ((meaning program records cursors).records b) := by
  induction program generalizing records cursors with
  | halt => exact wf
  | call bank client words next ih =>
    let first := PaperRequestProgram.meaning client (cursors bank) (records bank)
    change ∀ b, PaperHashHistory.WellFormed width ((meaning
      (next first.answer) (put records bank first.records) (put cursors bank first.cursor)).records b)
    apply ih
    intro b
    by_cases equal : b=bank
    · subst b
      simpa only [put,ite_true] using
        PaperRequestProgram.meaning_wellFormed client (cursors bank) (records bank) (wf bank)
    · simpa only [put,ite_eq_right equal] using wf b

theorem pop_certificate_canonical {width : Nat} (bits : Nat) (V order : List Nat) (source v time : Nat)
    (records : Records) (cursors : Cursors) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (h : StoredRep bits records state graph order) (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (hn : state.base.certificate.next+2<2^bits)
    (registered : ∀ cell w, (PaperRecordingFront.peek state.base.partition).value=some (cell,w) → w∈V)
    (canonical : Canonical bits V (records .certificate)) :
    Canonical bits V ((meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time)
      records cursors).records .certificate) := by
  let cursor := PaperLinearPolicy.choose (cursors .certificate) (records .certificate).length
  let client := PaperWholeSpaceInstalled.pop width bits state.base.certificate.next state.base.nextSlot source v time
  let b := PaperRequestProgram.meaning client cursor (records .certificate)
  have member := PaperWholeSpacePopMember.installed_canonical (width:=width) bits V source v time
    (records .certificate) state.base order cursor h.word.certificate h.word.closed h.live h.owned
    (by omega) size hs hv ht hn registered canonical
  have installed := PaperWholeSpaceInstalled.pop_correct (width:=width) bits source v time order
    (records .certificate) state.base cursor h.word.certificate h.word.closed h.live h.owned h.legal
    (by omega) size hs hv ht hn
  let next := popped state source v time
  have represented : PaperMemberWordModel.Rep bits b.records next.base.partition.members :=
    installed.1.represented.partition.members
  have finished := PaperMemberWordEmpty.meaning_correct (width:=width) bits source b.records
    next.base.partition.members b.cursor represented (by omega) (by omega) hs
  simp only [pop,meaning_charge,meaning_bind,meaning_lift,put,ite_true]
  change Canonical bits V
    (PaperRequestProgram.meaning (PaperMemberWordEmpty.program width bits source) b.cursor b.records).records
  rw [finished]
  exact member

theorem advance_inventory {width : Nat} (bits source v time : Nat) (V : List Nat)
    (records : Records) (cursors : Cursors) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (h : StoredRep bits records state graph order) (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (registered : History.vertices (interpret cells shape) ⊆ V)
    (canonical : Canonical bits V (records .certificate))
    (wf : ∀ b,PaperHashHistory.WellFormed width (records b))
    (closed : PaperRowWordModel.Closed bits graph.outgoing) (hg : PaperGraphIndex.Model E graph)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ u ∈ PaperFirstHitPass.neighbors graph.outgoing v, PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let changed := advanced succ state source v time
    let view := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)) records cursors
    Canonical bits V (view.records .certificate) ∧
      (((view.records .certificate).map Prod.fst).filter (fun q => @decide
        (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
        (Classical.propDecidable _))).length ≤
      12 * (CertificateFootprint.allocated changed.base.certificate).length + 3 * V.length + 2 := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  change state.base.certificate.next+2*(succ v).length+4<2^bits at hn
  let p := popped state source v time
  let live := if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order
  let gone := IndexedOwners.eraseMembers cells source v
  let popProgram := pop width bits state.base.certificate.next state.base.nextSlot source v time
  let a := meaning popProgram records cursors
  have pa := pop_correct (width:=width) bits source v time order records cursors state graph h hw size hs hv ht (by omega)
  obtain ⟨popShape,popModel,popHistory⟩ := popped_model state source v time cells order shape model front pa.1.live
  have members : ∀ cell w,(PaperRecordingFront.peek state.base.partition).value=some (cell,w) → w∈V := by
    intro cell w found
    rw [(PaperRecordingFront.peek_refines state.base.partition).1,front] at found
    have same := Option.some.inj found
    have vertex : v∈cells source := by
      obtain ⟨_,_,_,row⟩ := IndexedFront.peek_some state.base.partition cells order source v model.partition front
      rw [row]
      exact List.mem_cons_self
    have active := model.active source ((model.partition.live source).mp (by
      intro empty
      simp only [empty,List.not_mem_nil] at vertex))
    have eq : v=w := congrArg Prod.snd same
    rw [←eq]
    exact registered (BoundaryParent.slot_vertices cells shape source v active vertex)
  have pc := pop_certificate_canonical (width:=width) bits V order source v time records cursors state graph
    h hw size hs hv ht (by omega) members canonical
  have retained : History.vertices (interpret gone popShape) ⊆ V := by
    intro w present
    rw [popHistory] at present
    exact registered ((History.pop_vertices v time _).mem_iff.mp present)
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨rows,rowModel,_⟩ := hg.1
  let b := meaning (PaperStoredSearchRead.read width bits v .outgoing (PaperRowWordModel.native graph.outgoing))
    a.records a.cursors
  have read := read_correct (width:=width) bits v .outgoing a.records a.cursors graph.outgoing rows
    pa.1.word.outgoing closed rowModel (by omega) hv
  have kept : b.records = a.records := read.2.1
  have repB : StoredRep bits b.records p graph live := by rw [kept]; exact pa.1
  have wfB : PaperHashHistory.WellFormed width (b.records .certificate) := by
    rw [kept]
    exact banks_wellFormed popProgram records cursors wf .certificate
  have canB : Canonical bits V (b.records .certificate) := by rw [kept]; exact pc
  have growth := PaperRefineWord.pop_counters state.base source v time
  have node : p.base.certificate.next+2*(succ v).length+2<2^bits := by
    have ceiling : p.base.certificate.next≤state.base.certificate.next+2 := growth.1
    omega
  have slot : PaperMemberWordModel.Cell bits (p.base.nextSlot+(succ v).length+1) := hslot
  have result := PaperWholeSpaceSweep.refine_inventory (width:=width) bits V (succ v) v time
    (b.records .certificate) p.base (b.cursors .certificate) gone live popShape (E v) popModel
    (inputs.1 v) (inputs.2.1 v) repB.word.certificate repB.word.closed wfB repB.owned repB.legal
    hw size labels hv ht node slot retained canB
  dsimp only
  simp only [advance,meaning_charge,meaning_bind,pa.2.1,meaning_lift,put,ite_true]
  have answer : b.answer=succ v := read.1
  dsimp only [b,a,popProgram] at answer
  rw [answer]
  exact result

end DynamicLexBFS.PaperWholeSpaceStoredStep
