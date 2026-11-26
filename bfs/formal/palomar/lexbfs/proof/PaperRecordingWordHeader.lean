module
public import PaperRecordingWordReplay

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordHeader
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord

def vacant : CertificateMachine.State Nat := ⟨IndexedSeed.empty,⟨fun _ => none,2⟩,fun _ => none,2⟩
def rooted : CertificateMachine.State Nat := ⟨IndexedSeed.empty,CertificateRecord.initial 1,CertificateCellMap.initial 1,2⟩
def state (splitRoot : Bool) : CertificateMachine.State Nat :=
  if splitRoot then
    ⟨IndexedSeed.empty,(PaperRecordingStep.fork (CertificateRecord.initial 1) 1 .root 0 (.cell 2) (.cell 1)).value,
      CertificateCellMap.hitMap (CertificateCellMap.initial 1) 1 2 2,3⟩
  else rooted
def splitRoot : List Nat → Bool | [] => false | _::_ => true
def rows (r : Nat) (C : List Nat) : List (Nat × List Nat) :=
  if C=[] then [(1,[r])] else [(2,[r]),(1,C)]

theorem vacant_model (bits : Nat) (hsize : 7<2^bits) : Rep bits [] vacant ∧ Closed bits vacant :=
  ⟨⟨PaperOuterWordModel.empty_rep bits,PaperCertificateWord.empty_rep bits,PaperCellMapWord.empty_rep bits⟩,
    ⟨PaperOuterWordModel.empty_closed bits,PaperCellWordRange.empty_cells bits,PaperCertificateWord.empty_closed bits,
      PaperCellMapWord.empty_closed bits,by change 2<2^bits;omega,by change 4<2^bits;omega⟩⟩

theorem node_model {width : Nat} (bits i : Nat) (value : Option (Node Nat)) (records : List Entry)
    (old : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records old) (hc : Closed bits old)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits)
    (hv : ∀ node,value=some node → PaperCertificateWord.Bound bits (PaperCertificateWord.row node)) :
    let view := meaning (PaperCertificateWord.writeFrom width bits i value 7) c records
    let out := withCertificate old ⟨CertificateHeap.write old.certificate.heap i value,old.certificate.next⟩
    Rep bits view.records out ∧ Closed bits out ∧ view.words=448 ∧ view.calls=7 := by
  have hp := PaperCertificateWord.write_correct bits i value records old.certificate.heap c hm.certificate hc.certificate hw (by omega) hi hv
  exact ⟨⟨PaperCertificateWord.frame_partition bits records _ old.partition (by omega) hm.partition hp.2.2.2.2,hp.1,
      PaperCellMapWord.node_frame bits records _ old.cellNode hm.map hsize hp.2.2.2.2⟩,
    ⟨hc.partition,hc.cells,hp.2.1,hc.map,hc.counter,hc.slot⟩,hp.2.2.1,hp.2.2.2.1⟩

theorem map_model {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry)
    (old : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records old) (hc : Closed bits old)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hcell : cell<2^bits) (hv : ∀ n,value=some n → n<2^bits) :
    let view := meaning (PaperCellMapWord.write width bits cell value) c records
    let out := withMap old (CertificateCellMap.put old.cellNode cell value) old.nextSlot
    Rep bits view.records out ∧ Closed bits out ∧ view.words=64 ∧ view.calls=1 := by
  refine ⟨⟨PaperCellMapWord.write_partition_frame bits cell value records old.partition hm.partition hw hsize hcell hv,
    PaperCellMapWord.write_node_frame bits cell value records old.certificate.heap hm.certificate hw hsize hcell hv,
    PaperCellMapWord.write_rep bits cell value records old.cellNode hm.map hw hsize hcell hv⟩,
    ⟨hc.partition,hc.cells,hc.certificate,PaperCellMapWord.write_closed bits cell value old.cellNode hc.map hv,hc.counter,hc.slot⟩,rfl,rfl⟩

def program (width bits : Nat) (cut : Bool) : Program width (Nat × Nat) :=
  bind (PaperCertificateWord.writeFrom width bits 1 (some ⟨0,0,.cell 1⟩) 7) (fun _ =>
    bind (PaperCellMapWord.write width bits 1 (some 1)) (fun _ =>
      if cut then
        bind (PaperCertificateWord.fork width bits 2 1 .root 0 (.cell 2) (.cell 1)) (fun next =>
          bind (PaperCellMapWord.hit width bits 1 2 2) (fun _ => .halt (next,3) 64))
      else .halt (2,2) 64))

theorem program_correct {width : Nat} (bits : Nat) (cut : Bool) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) :
    let view := meaning (program width bits cut) c []
    Correct bits view (state cut) ∧ view.words≤4096 ∧ view.calls≤64 := by
  have he := vacant_model bits hsize
  let a := meaning (PaperCertificateWord.writeFrom width bits 1 (some ⟨0,0,.cell 1⟩) 7) c []
  let nodeState := withCertificate vacant ⟨CertificateHeap.write vacant.certificate.heap 1 (some ⟨0,0,.cell 1⟩),2⟩
  have ha := node_model (width:=width) bits 1 (some ⟨0,0,.cell 1⟩) [] vacant c he.1 he.2 (by omega) hsize (by omega) (by
    intro node hn;cases hn
    change 0<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 1<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 0<2^bits
    omega)
  let b := meaning (PaperCellMapWord.write width bits 1 (some 1)) a.cursor a.records
  have hb := map_model (width:=width) bits 1 (some 1) a.records nodeState a.cursor ha.1 ha.2.1 (by omega) hsize (by omega)
    (by intro n hn;cases hn;omega)
  have hr : Rep bits b.records rooted ∧ Closed bits rooted := ⟨hb.1,hb.2.1⟩
  cases cut with
  | false =>
    simp only [program,Bool.false_eq_true,ite_false,meaning_bind,meaning]
    refine ⟨⟨hr.1,hr.2,rfl⟩,?_,?_⟩
    · change a.words+(b.words+64)≤4096
      have haw : a.words=448 := ha.2.2.1;have hbw : b.words=64 := hb.2.2.1;omega
    · change a.calls+(b.calls+0)≤64
      have hac : a.calls=7 := ha.2.2.2;have hbc : b.calls=1 := hb.2.2.2;omega
  | true =>
    let recorded := PaperRecordingStep.fork rooted.certificate 1 .root 0 (.cell 2) (.cell 1)
    let d := meaning (PaperCertificateWord.fork width bits 2 1 .root 0 (.cell 2) (.cell 1)) b.cursor b.records
    have hd := PaperCertificateWord.fork_correct (width:=width) bits 1 .root 0 (.cell 2) (.cell 1) b.records rooted.certificate b.cursor
      hr.1.certificate hr.2.certificate (by omega) (by omega) (by omega) (by change 2+2<2^bits;omega) (by omega) True.intro
      (by change 2<2^bits;omega) (by change 1<2^bits;omega)
    have hdm := certificate_model bits b.records rooted d recorded hr.1 hr.2 hsize hd
    let e := meaning (PaperCellMapWord.hit width bits 1 2 2) d.cursor d.records
    have he := PaperCellMapWord.hit_correct (width:=width) bits 1 2 2 d.records rooted.cellNode d.cursor hdm.1.map hdm.2.map
      (by omega) hsize (by omega) (by omega) (by omega)
    have hef := PaperCellMapWord.hit_frames (width:=width) bits 1 2 2 d.records recorded.value.heap rooted.partition d.cursor
      hdm.1.certificate hdm.1.partition (by omega) hsize (by omega) (by omega) (by omega)
    have hrep : Rep bits e.records (state true) := ⟨hef.2,hef.1,he.1⟩
    have hclosed : Closed bits (state true) := ⟨hdm.2.partition,hdm.2.cells,hdm.2.certificate,he.2.1,hdm.2.counter,by change 6<2^bits;omega⟩
    have hs := PaperCertificateWord.source_bounds rooted.certificate 1 .root 0 (.cell 2) (.cell 1) (.cell 0) 0 0 false
    simp only [program,ite_true,meaning_bind,meaning]
    refine ⟨⟨hrep,hclosed,?_⟩,?_,?_⟩
    · change (d.answer,3)=(recorded.value.next,3)
      have heq : d.answer=recorded.value.next := hd.answer
      exact congrArg (fun n => (n,3)) heq
    · change a.words+(b.words+(d.words+(e.words+64)))≤4096
      have haw : a.words=448 := ha.2.2.1;have hbw : b.words=64 := hb.2.2.1;have hew : e.words=128 := he.2.2.1
      have hdw : d.words=recorded.words+448*recorded.requests := hd.words
      change recorded.words≤256 ∧ recorded.requests≤4 ∧ _ at hs
      omega
    · change a.calls+(b.calls+(d.calls+(e.calls+0)))≤64
      have hac : a.calls=7 := ha.2.2.2;have hbc : b.calls=1 := hb.2.2.2;have hec : e.calls=2 := he.2.2.2
      have hdc : d.calls=7*recorded.requests := hd.calls
      change recorded.words≤256 ∧ recorded.requests≤4 ∧ _ at hs
      omega

theorem state_counters (cut : Bool) : (state cut).certificate.next≤4 ∧ (state cut).nextSlot≤3 := by
  cases cut <;> decide

theorem header_source (r : Nat) (C : List Nat) :
    state (splitRoot C)=CollapseView.join (PaperRecordingSeed.view r C).value.state IndexedSeed.empty := by
  cases C <;> rfl

theorem rows_source (r : Nat) (C : List Nat) : rows r C=(PaperRecordingSeed.view r C).value.rows := by
  cases C <;> rfl

end DynamicLexBFS.PaperRecordingWordHeader
