module
public import PaperRecordingWordHeader

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordSeed
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord

def seeded (rows : List (Nat × List Nat)) (old : CertificateMachine.State Nat) : CertificateMachine.State Nat :=
  withPart old (PaperRecordingSeed.seedRows rows old.partition).value

def seedRows (width bits : Nat) : List (Nat × List Nat) → Program width Unit
  | [] => .halt () 64
  | (cell,vs)::rest => charge 64 (bind (PaperOuterWordProgram.appendCell width bits cell vs) (fun _ => seedRows width bits rest))

theorem seed_correct {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (records : List Entry)
    (old : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records old) (hc : Closed bits old)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hr : ∀ row,row∈rows → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v) :
    let view := meaning (seedRows width bits rows) c records
    Rep bits view.records (seeded rows old) ∧ Closed bits (seeded rows old) ∧
    view.words=(PaperRecordingSeed.seedRows rows old.partition).words ∧
    view.calls=(PaperRecordingSeed.seedRows rows old.partition).requests := by
  induction rows generalizing records old c with
  | nil => exact ⟨hm,hc,rfl,rfl⟩
  | cons row rest ih =>
    rcases row with ⟨cell,vs⟩
    have hrow := hr (cell,vs) List.mem_cons_self
    let firstSource := PaperRecordingCells.appendCell old.partition cell vs
    let first := meaning (PaperOuterWordProgram.appendCell width bits cell vs) c records
    have hp := PaperOuterWordProgram.append_correct (width:=width) bits cell vs records old.partition c hm.partition hc.partition (by omega) (by omega) hrow.2 hrow.1
    have hf := PaperRecordingWordFrame.append_frame (width:=width) bits cell vs records old.partition c hm.partition hc.partition (by omega) (by omega) hrow.2 hrow.1
    have hpm := part_model bits records old first firstSource.value hm hc hsize hp.represented hp.closed
      (PaperCellWordRange.append_cells bits cell vs old.partition hc.cells hrow.1) hf
    have ht := ih first.records (withPart old firstSource.value) first.cursor hpm.1 hpm.2
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    simp only [seedRows,meaning_charge,meaning_bind]
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · change first.words+(meaning (seedRows width bits rest) first.cursor first.records).words+64=
        firstSource.words+(PaperRecordingSeed.seedRows rest firstSource.value).words+64
      rw [hp.words,ht.2.2.1] <;> rfl
    · change first.calls+(meaning (seedRows width bits rest) first.cursor first.records).calls=
        firstSource.requests+(PaperRecordingSeed.seedRows rest firstSource.value).requests
      rw [hp.calls,ht.2.2.2] <;> rfl

theorem seed_bounds {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (records : List Entry)
    (old : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records old) (hc : Closed bits old)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hr : ∀ row,row∈rows → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v) :
    let view := meaning (seedRows width bits rows) c records
    view.words≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) ∧
    view.calls≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) := by
  have hp := seed_correct bits rows records old c hm hc hw hsize hr
  have hb := (PaperRecordingSeed.seedRows_refines rows old.partition).2
  dsimp only
  rw [hp.2.2.1,hp.2.2.2]
  unfold PaperVerifierMeter.units at hb
  omega

theorem erase_mem (r : Nat) (V : List Nat) : ∀ v,v∈(PaperRecordingSeed.erase r V).value → v∈V := by
  induction V with
  | nil => intro v hv;cases hv
  | cons a V ih =>
    by_cases he : a=r
    · intro v hv
      exact List.mem_cons_of_mem a (by simpa only [PaperRecordingSeed.erase,ite_eq_left he] using hv)
    · intro v hv
      have hm : v=a ∨ v∈(PaperRecordingSeed.erase r V).value := by
        simpa only [PaperRecordingSeed.erase,ite_eq_right he,List.mem_cons] using hv
      rcases hm with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem a (ih v h)

theorem rows_bounded (bits r : Nat) (C : List Nat) (hsize : 7<2^bits)
    (hr : PaperMemberWordModel.Vertex bits r) (hv : ∀ v,v∈C → PaperMemberWordModel.Vertex bits v) :
    ∀ row,row∈PaperRecordingWordHeader.rows r C →
      PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v := by
  intro row hrow
  by_cases hc : C=[]
  · have he : row=(1,[r]) := by
      simpa only [PaperRecordingWordHeader.rows,ite_eq_left hc,List.mem_singleton] using hrow
    cases he
    exact ⟨by change 2<2^bits;omega,fun v h => by have heq := List.mem_singleton.mp h;cases heq;exact hr⟩
  · have he : row=(2,[r]) ∨ row=(1,C) := by
      simpa only [PaperRecordingWordHeader.rows,ite_eq_right hc,List.mem_cons,List.not_mem_nil,or_false] using hrow
    rcases he with h | h
    · cases h
      exact ⟨by change 4<2^bits;omega,fun v h => by have heq := List.mem_singleton.mp h;cases heq;exact hr⟩
    · cases h
      exact ⟨by change 2<2^bits;omega,hv⟩

def create (width bits r : Nat) (V : List Nat) : Program width (Nat × Nat) :=
  let residue := PaperRecordingSeed.erase r V
  charge (residue.words+128) (bind (PaperRecordingWordHeader.program width bits (PaperRecordingWordHeader.splitRoot residue.value)) (fun regs =>
    bind (seedRows width bits (PaperRecordingWordHeader.rows r residue.value)) (fun _ => .halt regs 0)))

theorem create_state (r : Nat) (V : List Nat) :
    (PaperRecordingSeed.create r V).value.1=
      seeded (PaperRecordingWordHeader.rows r (PaperRecordingSeed.erase r V).value)
        (PaperRecordingWordHeader.state (PaperRecordingWordHeader.splitRoot (PaperRecordingSeed.erase r V).value)) := by
  rw [PaperRecordingWordSource.create_base,PaperRecordingWordHeader.header_source]
  simp only [seeded,PaperRecordingWordHeader.rows_source]
  rfl

theorem create_correct {width : Nat} (bits r : Nat) (V : List Nat) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) :
    let view := meaning (create width bits r V) c []
    Correct bits view (PaperRecordingSeed.create r V).value.1 ∧
    view.words≤65536*(V.length+1) ∧ view.calls≤8192*(V.length+1) := by
  let residue := PaperRecordingSeed.erase r V
  let rows := PaperRecordingWordHeader.rows r residue.value
  let header := PaperRecordingWordHeader.state (PaperRecordingWordHeader.splitRoot residue.value)
  let first := meaning (PaperRecordingWordHeader.program width bits (PaperRecordingWordHeader.splitRoot residue.value)) c []
  have hf := PaperRecordingWordHeader.program_correct bits (PaperRecordingWordHeader.splitRoot residue.value) c hw hsize
  have hrows := rows_bounded bits r residue.value hsize hr (fun v h => hv v (erase_mem r V v h))
  let last := meaning (seedRows width bits rows) first.cursor first.records
  have ht := seed_correct bits rows first.records header first.cursor hf.1.represented hf.1.closed hw hsize hrows
  have hb := seed_bounds bits rows first.records header first.cursor hf.1.represented hf.1.closed hw hsize hrows
  have he := PaperRecordingSeed.erase_refines r V
  have hlength : residue.value.length≤V.length := he.2.2
  have hmass : rows.length+PaperRecordingStep.rowMass rows≤residue.value.length+3 := by
    change (PaperRecordingWordHeader.rows r residue.value).length+PaperRecordingStep.rowMass (PaperRecordingWordHeader.rows r residue.value)≤residue.value.length+3
    rw [PaperRecordingWordHeader.rows_source,(PaperRecordingSeed.view_refines r residue.value).1]
    exact PaperRecordingSeed.view_rows r residue.value
  simp only [create,meaning_charge,meaning_bind,meaning]
  rw [create_state]
  refine ⟨⟨ht.1,ht.2.1,?_⟩,?_,?_⟩
  · exact hf.1.answer
  · change first.words+(last.words+0)+(residue.words+128)≤65536*(V.length+1)
    have hfw : first.words≤4096 := hf.2.1
    have hlw : last.words≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) := hb.1
    have hew : residue.words≤128*V.length+64 := by
      have h := he.2.1;change residue.words+residue.requests≤128*V.length+64 at h;omega
    omega
  · change first.calls+(last.calls+0)≤8192*(V.length+1)
    have hfc : first.calls≤64 := hf.2.2
    have hlc : last.calls≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) := hb.2
    omega

theorem create_counters (r : Nat) (V : List Nat) :
    (PaperRecordingSeed.create r V).value.1.certificate.next≤4 ∧ (PaperRecordingSeed.create r V).value.1.nextSlot≤3 := by
  rw [create_state]
  exact PaperRecordingWordHeader.state_counters _

end DynamicLexBFS.PaperRecordingWordSeed
