module
public import PaperStoredSearchPop

@[expose] public section

set_option maxRecDepth 2048

/-! The executed pop/done write is followed by the actual outgoing-row
read and existing grouped refinement. Returned registers and all four banks
are consumed directly. Source equality includes the visited-index law. -/
namespace DynamicLexBFS.PaperStoredSearchAdvance
open PaperBankProgram PaperStoredSearchRead PaperStoredSearchPop PaperHashBuckets PaperLinearCursor

theorem source_advance (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) :
    (LeafMachine.advance succ state source v time).1=
      withBase (popped state source v time)
        (PaperRecordingStep.refine (popped state source v time).base (succ v) v time).value := by
  rw [←(PaperLeafStep.advance_refines succ state source v time).1] <;> rfl

theorem counters (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) :
    (LeafMachine.advance succ state source v time).1.base.certificate.next≤state.base.certificate.next+2*((succ v).length+1) ∧
    (LeafMachine.advance succ state source v time).1.base.nextSlot≤state.base.nextSlot+(succ v).length := by
  have hp := PaperRefineWord.pop_counters state.base source v time
  have hr := PaperRecordingWordStep.refine_counters (popped state source v time).base (succ v) v time
  rw [source_advance]
  dsimp only [withBase]
  change _≤state.base.certificate.next+2*((succ v).length+1) ∧ _≤state.base.nextSlot+(succ v).length
  change (popped state source v time).base.certificate.next≤state.base.certificate.next+2 ∧
    (popped state source v time).base.nextSlot=state.base.nextSlot at hp
  omega

def advance (width bits next slot source v time : Nat) (outgoing : PaperRowWordModel.Native) : Program width (Nat × Nat) :=
  charge 128 (bind (pop width bits next slot source v time) (fun regs =>
    bind (PaperStoredSearchRead.read width bits v .outgoing outgoing) (fun neighbors =>
      lift .certificate (PaperRefineWord.refine width bits regs.1 regs.2 neighbors v time))))

theorem advance_correct {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (rows : Nat → List Nat)
    (hm : Post bits records state graph) (hc : PaperRowWordModel.Closed bits graph.outgoing)
    (hg : CircularIndex.Model graph.outgoing rows) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    let view := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)) records cursors
    let changed := (LeafMachine.advance (PaperFirstHitPass.neighbors graph.outgoing) state source v time).1
    Post bits view.records changed graph ∧ view.answer=(changed.base.certificate.next,changed.base.nextSlot) ∧
    view.words≤4194304*((PaperFirstHitPass.neighbors graph.outgoing v).length+1) ∧
    view.calls≤1024*((PaperFirstHitPass.neighbors graph.outgoing v).length+1) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  change state.base.certificate.next+2*(succ v).length+4<2^bits at hn
  change PaperMemberWordModel.Cell bits (state.base.nextSlot+(succ v).length+1) at hslot
  let p := popped state source v time
  let a := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
  have ra := pop_correct (width:=width) bits source v time records cursors state graph hm hw hsize hs hv ht (by omega)
  let b := meaning (PaperStoredSearchRead.read width bits v .outgoing (PaperRowWordModel.native graph.outgoing)) a.records a.cursors
  have rb := read_correct (width:=width) bits v .outgoing a.records a.cursors graph.outgoing rows ra.1.outgoing hc hg (by omega) hv
  have pb : Post bits b.records p graph := by rw [rb.2.1];exact ra.1
  have popCount := PaperRefineWord.pop_counters state.base source v time
  have nextRoom : p.base.certificate.next+2*(succ v).length+2<2^bits := by
    change p.base.certificate.next≤state.base.certificate.next+2 ∧ _ at popCount
    omega
  have slotRoom : PaperMemberWordModel.Cell bits (p.base.nextSlot+(succ v).length+1) := by
    change _ ∧ p.base.nextSlot=state.base.nextSlot at popCount
    rw [popCount.2];exact hslot
  let single := PaperRequestProgram.meaning
    (PaperRefineWord.refine width bits p.base.certificate.next p.base.nextSlot (succ v) v time)
    (b.cursors .certificate) (b.records .certificate)
  let c := meaning (lift .certificate (PaperRefineWord.refine width bits p.base.certificate.next p.base.nextSlot (succ v) v time)) b.records b.cursors
  have rc := PaperRefineWord.refine_correct (width:=width) bits (succ v) v time (b.records .certificate) p.base (b.cursors .certificate)
    pb.certificate pb.closed hw hsize (labels v) hv ht nextRoom slotRoom
  have pc : Post bits c.records (LeafMachine.advance succ state source v time).1 graph := by
    rw [source_advance]
    change Post bits (put b.records .certificate single.records)
      (withBase p (PaperRecordingStep.refine p.base (succ v) v time).value) graph
    exact base_post bits b.records p graph pb _ single.records rc.1.represented rc.1.closed
  have canswer : c.answer=((LeafMachine.advance succ state source v time).1.base.certificate.next,
      (LeafMachine.advance succ state source v time).1.base.nextSlot) := by
    rw [source_advance]
    exact rc.1.answer
  have cw : c.words≤65536*((succ v).length+1)+128 := by
    change single.words+128≤_;have h : single.words≤65536*((succ v).length+1) := rc.2.1;omega
  have cc : c.calls≤256*((succ v).length+1)+1 := by
    change single.calls+1≤_;have h : single.calls≤256*((succ v).length+1) := rc.2.2;omega
  have normal : meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
        (PaperRowWordModel.native graph.outgoing)) records cursors=
      ⟨c.answer,c.records,c.cursors,a.words+(b.words+c.words)+128,a.calls+(b.calls+c.calls)⟩ := by
    simp only [advance,meaning_charge,meaning_bind]
    rw [ra.2.1,rb.1] <;> rfl
  rw [normal]
  refine ⟨pc,canswer,?_,?_⟩
  · change a.words+(b.words+c.words)+128≤4194304*((succ v).length+1)
    have aw : a.words≤8192 := ra.2.2.1
    have bw : b.words≤2097152*((succ v).length+1) := rb.2.2.2.1
    omega
  · change a.calls+(b.calls+c.calls)≤1024*((succ v).length+1)
    have ac : a.calls≤128 := ra.2.2.2
    have bc : b.calls=3 := rb.2.2.2.2
    omega

end DynamicLexBFS.PaperStoredSearchAdvance
