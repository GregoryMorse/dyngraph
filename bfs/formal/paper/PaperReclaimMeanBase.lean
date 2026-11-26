module
public import PaperLeafFringeMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / S03.maintenance: LEX:extra:reclamation, LEX:lem:correction
and LEX:thm:complexity. Reuse the existing node and map clients. The two
banks are the certificate and done banks already used by reconstruction. -/
namespace DynamicLexBFS.PaperReclaimMeanBase
open History CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperLeafFringeMean

structure Rep (bits : Nat) (records doneRecords : List Entry) (state : CertificateReclaim.Stores Nat) : Prop where
  heap : PaperCertificateWord.Rep bits records state.heap
  cell : PaperCellMapWord.Rep bits records state.cell
  done : PaperPositionWordModel.Rep bits doneRecords state.done

def Frame (bits : Nat) (before after : List Entry) :=
  PaperIndexedWordFrame.Keeps (fun q => ¬PaperMachineFrame.Tagged bits q) before after

structure Stable (bits : Nat) (before beforeDone records doneRecords : List Entry)
    (state : CertificateReclaim.Stores Nat) : Prop where
  represented : Rep bits records doneRecords state
  heap_closed : PaperCertificateWord.Closed bits state.heap
  frame : Frame bits before records
  certificate_length : records.length≤before.length
  done_length : doneRecords.length≤beforeDone.length

theorem node_frame (bits : Nat) (before after : List Entry) (hsize : 7<2^bits)
    (hf : PaperCertificateWord.Frame bits before after) : Frame bits before after := by
  intro q hq
  apply hf q
  rintro ⟨i,f,hi,hf,he⟩
  exact hq ⟨i,f,hi,by omega,he⟩

theorem cell_frame {width : Nat} (bits cell : Nat) (records : List Entry)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits) :
    Frame bits records (after records (PaperCellMapWord.action width bits cell none)) := by
  intro q hq
  exact PaperCellMapWord.write_other bits cell none records hw hsize hc (by intro n he;cases he) q
    (by intro he;exact hq ⟨cell,7,hc,hsize,he⟩)

theorem node_data_bound (bits : Nat) (node : Node Nat) (hb : PaperCertificateWord.Bound bits (PaperCertificateWord.row node)) :
    PaperCertificateWord.DataBound bits node.data :=
  ⟨hb.1,Nat.two_pow_pos bits,Nat.two_pow_pos bits,hb.2.2.2⟩

theorem rows_shrink (width bits i n : Nat) (records : List Entry) :
    (PaperCertificateWord.rowsFrom width bits i none n records).length≤records.length := by
  induction n generalizing records with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have ht := ih (after records (PaperCertificateWord.action width bits i n none))
    have hs : (after records (PaperCertificateWord.action width bits i n none)).length≤records.length :=
      List.length_filter_le _ _
    exact Nat.le_trans ht hs

theorem after_growth {width : Nat} (records : List Entry) (action : PaperHashChain.Action width) :
    (after records action).length≤records.length+1 := by
  cases action with
  | get key => change records.length≤records.length+1;omega
  | erase key =>
    have h : (PaperHashChain.dropRecords key.val records).length≤records.length := List.length_filter_le _ _
    exact Nat.le_trans h (by omega)
  | put key value =>
    change (PaperHashChain.dropRecords key.val records).length+1≤records.length+1
    exact Nat.add_le_add_right (List.length_filter_le _ _) 1

def eraseCertificate (width bits i : Nat) (data : Data Nat) : Program width Unit :=
  charge 64 (bind (PaperCertificateWord.writeFrom width bits i none 7) (fun _ =>
    match data with
    | .cell cell => PaperCellMapWord.write width bits cell none
    | .done _ _ | .branch _ _ _ _ => .halt () 0))

def eraseDone (width bits : Nat) (data : Data Nat) : Program width Unit :=
  match data with
  | .done v _ => PaperPositionWordProgram.clears width bits [v]
  | .cell _ | .branch _ _ _ _ => .halt () 0

structure EraseCorrect (bits : Nat) (before beforeDone : List Entry)
    (a b : View Unit) (state : CertificateReclaim.Stores Nat) : Prop where
  represented : Rep bits a.records b.records state
  frame : Frame bits before a.records
  heap_closed : PaperCertificateWord.Closed bits state.heap
  certificate_length : a.records.length≤before.length
  done_length : b.records.length≤beforeDone.length
  certificate_words : a.words≤1024
  certificate_calls : a.calls≤8
  done_words : b.words≤128
  done_calls : b.calls≤1

theorem erase_correct {width : Nat} (bits i : Nat) (data : Data Nat)
    (state : CertificateReclaim.Stores Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits)
    (hd : PaperCertificateWord.DataBound bits data) :
    EraseCorrect bits records doneRecords
      (meaning (eraseCertificate width bits i data) cc records)
      (meaning (eraseDone width bits data) dc doneRecords) (CertificateReclaim.eraseRoot state i data) := by
  let a := meaning (PaperCertificateWord.writeFrom width bits i none 7) cc records
  have ha := PaperCertificateWord.write_correct bits i none records state.heap cc hm.heap hc hw (by omega) hi
    (by intro n he;cases he)
  have hmap := PaperCellMapWord.node_frame bits records a.records state.cell hm.cell hsize ha.2.2.2.2
  have hf := node_frame bits records a.records hsize ha.2.2.2.2
  have hlen : a.records.length≤records.length := by
    change (meaning (PaperCertificateWord.writeFrom width bits i none 7) cc records).records.length≤records.length
    rw [(PaperCertificateWord.write_meaning width bits i 7 none records cc).1]
    exact rows_shrink width bits i 7 records
  unfold eraseCertificate
  rw [meaning_charge,meaning_bind]
  cases data with
  | cell cell =>
    have hcell : cell<2^bits := hd.2.2.2.1
    have nm := PaperCellMapWord.write_node_frame bits cell none a.records (write state.heap i none)
      ha.1 hw hsize hcell (by intro n he;cases he)
    have cm := PaperCellMapWord.write_rep bits cell none a.records state.cell hmap hw hsize hcell (by intro n he;cases he)
    have cf := cell_frame bits cell a.records hw hsize hcell
    have cl : (after a.records (PaperCellMapWord.action width bits cell none)).length≤a.records.length :=
      List.length_filter_le _ _
    refine ⟨⟨nm,cm,hm.done⟩,PaperIndexedWordFrame.keeps_trans _ records a.records _ hf cf,
      ha.2.1,Nat.le_trans cl hlen,Nat.le_refl _,?_,?_,by change 0≤128;decide,by change 0≤1;decide⟩
    · change a.words+64+64≤1024
      have h : a.words=448 := ha.2.2.1
      omega
    · change a.calls+1≤8
      have h : a.calls=7 := ha.2.2.2.1
      omega
  | done v t =>
    have hv : v<2^bits := hd.2.2.2.1
    have dm := PaperPositionWordProgram.clears_meaning (width:=width) bits [v] dc doneRecords state.done hm.done
      (by omega) (by intro x hx;have he:=List.mem_singleton.mp hx;simpa only [he] using hv)
    have dl : (meaning (PaperPositionWordProgram.clears width bits [v]) dc doneRecords).records.length≤doneRecords.length :=
      List.length_filter_le _ _
    refine ⟨⟨ha.1,hmap,dm.1⟩,hf,ha.2.1,hlen,dl,?_,?_,?_,?_⟩
    · change a.words+0+64≤1024
      have h : a.words=448 := ha.2.2.1
      omega
    · change a.calls+0≤8
      have h : a.calls=7 := ha.2.2.2.1
      omega
    · change (meaning (PaperPositionWordProgram.clears width bits [v]) dc doneRecords).words≤128
      rw [dm.2.2];change 36≤128;decide
    · change (meaning (PaperPositionWordProgram.clears width bits [v]) dc doneRecords).calls≤1
      rw [dm.2.1];change 1≤1;decide
  | branch kind time left right =>
    refine ⟨⟨ha.1,hmap,hm.done⟩,hf,ha.2.1,hlen,Nat.le_refl _,?_,?_,by change 0≤128;decide,by change 0≤1;decide⟩
    · change a.words+0+64≤1024
      have h : a.words=448 := ha.2.2.1
      omega
    · change a.calls+0≤8
      have h : a.calls=7 := ha.2.2.2.1
      omega

def erase {width : Nat} (bits i : Nat) (data : Data Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result Banks :=
  let a := run seed (eraseCertificate width bits i data) old.certificate
  let b := run seed (eraseDone width bits data) old.done
  ⟨⟨a.value.2,b.value.2⟩,PaperVerifierMeter.units a+PaperVerifierMeter.units b+64,0⟩

set_option maxHeartbeats 1000000 in
theorem erase_mean {width : Nat} (bits i : Nat) (data : Data Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits) (hd : PaperCertificateWord.DataBound bits data)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (erase bits i data seed (old seed)).value) ∧
      Stable bits records doneRecords nr dr (CertificateReclaim.eraseRoot state i data) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (erase bits i data seed (old seed)))≤
        8388608*PaperAffineHash.samples width := by
  let p := eraseCertificate width bits i data
  let q := eraseDone width bits data
  let a := meaning p cc records
  let b := meaning q dc doneRecords
  have spec := erase_correct bits i data state records doneRecords cc dc hm hc hw hsize hi hd
  have ca : (meaning p cc records).calls≤8 := spec.certificate_calls
  have cb : (meaning q dc doneRecords).calls≤1 := spec.done_calls
  have la := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor) (by omega)
  have lb := PaperRequestMean.correct_mean (by omega : 2≤width) q (fun seed => (old seed).done)
    dc doneRecords (fun seed => (hold seed).done) (fun seed => (hold seed).done_cursor) (by omega)
  refine ⟨a.records,b.records,a.cursor,b.cursor,?_,
    ⟨spec.represented,spec.heap_closed,spec.frame,spec.certificate_length,spec.done_length⟩,?_⟩
  · intro seed
    exact ⟨(la.1 seed).1,(la.1 seed).2.2,(lb.1 seed).1,(lb.1 seed).2.2⟩
  · have cost : (fun seed => PaperVerifierMeter.units (erase bits i data seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate)+
          PaperVerifierMeter.units (run seed q (old seed).done)+64) := by funext seed;rfl
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate))≤
        4194304*PaperAffineHash.samples width := by
      have h : (meaning p cc records).words≤1024 := spec.certificate_words
      exact Nat.le_trans la.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by omega))
    have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed q (old seed).done))≤
        1048576*PaperAffineHash.samples width := by
      have h : (meaning q dc doneRecords).words≤128 := spec.done_words
      exact Nat.le_trans lb.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by omega))
    omega

def read {width : Nat} (bits i : Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result (Option (Node Nat) × Banks) :=
  let out := run seed (PaperCertificateWord.read width bits i) old.certificate
  ⟨(out.value.1,⟨out.value.2,old.done⟩),PaperVerifierMeter.units out+64,0⟩

theorem read_mean {width : Nat} (bits i : Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits)
    (hroom : records.length+16<2^(width-2)) :
    ∃ nc,
      (∀ seed,Models seed records doneRecords nc dc (read bits i seed (old seed)).value.2 ∧
        (read bits i seed (old seed)).value.1=state.heap i) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (read bits i seed (old seed)))≤
        4194304*PaperAffineHash.samples width := by
  have spec := PaperCertificateWord.read_meaning (width:=width) bits i records state.heap cc hm.heap hw (by omega) hi
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperCertificateWord.read width bits i)
    (fun seed => (old seed).certificate) cc records (fun seed => (hold seed).certificate)
    (fun seed => (hold seed).certificate_cursor) (by rw [spec];change records.length+7<2^(width-2);omega)
  refine ⟨PaperCertificateWord.advance 7 cc records.length,?_,?_⟩
  · intro seed
    have h:=law.1 seed;rw [spec] at h
    exact ⟨⟨h.1,h.2.2,(hold seed).done,(hold seed).done_cursor⟩,h.2.1⟩
  · have cost : (fun seed => PaperVerifierMeter.units (read bits i seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed (PaperCertificateWord.read width bits i) (old seed).certificate)+64) := by
      funext seed;rfl
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have h:=law.2;rw [spec] at h
    change PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
      (run seed (PaperCertificateWord.read width bits i) (old seed).certificate))≤
      (448+262144*(7+1))*PaperAffineHash.samples width at h
    omega

end DynamicLexBFS.PaperReclaimMeanBase
