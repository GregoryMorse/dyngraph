module
public import PaperExtractionWordMembers

@[expose] public section

namespace DynamicLexBFS.PaperExtractionWordRead
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord

def read (width bits memberFuel : Nat) : Nat → Nat → Program width (Option (Tree Nat))
  | 0,_ => .halt none 64
  | fuel+1,nodeId => bind (PaperCertificateWord.read width bits nodeId) (fun found =>
      match found with
      | none => .halt none 64
      | some node =>
          match node.data with
          | .cell cell => bind (PaperExtractionWordMembers.read width bits cell memberFuel) (fun members => .halt (members.map Tree.cell) 64)
          | .done v time => .halt (some (.done v time)) 64
          | .branch kind time left right =>
              bind (read width bits memberFuel fuel left) (fun l =>
                bind (read width bits memberFuel fuel right) (fun r =>
                  .halt (match l,r with | some a,some b => some (.branch kind time [] a b) | _,_ => none) 64)))

theorem read_meaning {width : Nat} (bits memberFuel fuel nodeId : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hi : nodeId<2^bits)
    (hcell : PaperExtractionWordDomain.Cells bits state.certificate.heap) :
    let view := meaning (read width bits memberFuel fuel nodeId) c records
    let out := PaperRecordingExtract.read state.certificate.heap state.partition.members.links memberFuel fuel nodeId
    view.answer=out.value ∧ view.records=records ∧ view.words≤out.words+448*out.requests ∧ view.calls≤7*out.requests := by
  induction fuel generalizing nodeId c with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ fuel ih =>
    let cursor := PaperCertificateWord.advance 7 c records.length
    have hd := PaperCertificateWord.read_meaning (width:=width) bits nodeId records state.certificate.heap c hm.certificate (by omega) (by omega) hi
    cases hh : state.certificate.heap nodeId with
    | none =>
      simp only [read,PaperRecordingExtract.read,meaning_bind,hd,hh]
      exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
    | some node =>
      rcases node with ⟨parent,born,data⟩
      cases data with
      | cell cell =>
        have hs := hcell nodeId parent born cell hh
        have hmemb := PaperExtractionWordMembers.read_meaning bits cell memberFuel records state.partition.members cursor
          hm.partition.members hc.partition.members hw (by omega) hs
        let members := meaning (PaperExtractionWordMembers.read width bits cell memberFuel) cursor records
        let source := PaperRecordingExtract.memberRead state.partition.members.links cell memberFuel
        simp only [read,PaperRecordingExtract.read,meaning_bind,hd,hh]
        refine ⟨?_,hmemb.2.1,?_,?_⟩
        · exact congrArg (fun out => out.map Tree.cell) hmemb.1
        · change 448+(members.words+64)≤source.words+64+448*(source.requests+1)
          have he : members.words=source.words := hmemb.2.2.1
          omega
        · change 7+(members.calls+0)≤7*(source.requests+1)
          have he : members.calls=source.requests := hmemb.2.2.2
          omega
      | done v time =>
        simp only [read,PaperRecordingExtract.read,meaning_bind,hd,hh]
        exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
      | branch kind time left right =>
        have hn := hc.certificate nodeId ⟨parent,born,.branch kind time left right⟩ hi hh
        have hlid : left<2^bits := PaperCertificateWord.field_bound bits _ 5 hn (by decide)
        have hrid : right<2^bits := PaperCertificateWord.field_bound bits _ 6 hn (by decide)
        let first := meaning (read width bits memberFuel fuel left) cursor records
        let second := meaning (read width bits memberFuel fuel right) first.cursor records
        let lsource := PaperRecordingExtract.read state.certificate.heap state.partition.members.links memberFuel fuel left
        let rsource := PaperRecordingExtract.read state.certificate.heap state.partition.members.links memberFuel fuel right
        have hl := ih left cursor hlid
        have hr := ih right first.cursor hrid
        simp only [read,PaperRecordingExtract.read,meaning_bind,hd,hh]
        rw [hl.2.1]
        refine ⟨?_,hr.2.1,?_,?_⟩
        · simp only [meaning]
          rw [hl.1,hr.1]
          cases (PaperRecordingExtract.read state.certificate.heap state.partition.members.links memberFuel fuel left).value <;>
            cases (PaperRecordingExtract.read state.certificate.heap state.partition.members.links memberFuel fuel right).value <;> rfl
        · change 448+(first.words+(second.words+64))≤lsource.words+rsource.words+64+448*(lsource.requests+rsource.requests+1)
          have hlw : first.words≤lsource.words+448*lsource.requests := hl.2.2.1
          have hrw : second.words≤rsource.words+448*rsource.requests := hr.2.2.1
          omega
        · change 7+(first.calls+(second.calls+0))≤7*(lsource.requests+rsource.requests+1)
          have hlc : first.calls≤7*lsource.requests := hl.2.2.2
          have hrc : second.calls≤7*rsource.requests := hr.2.2.2
          omega

def extract (width bits fuel memberFuel : Nat) : Program width (Option (Tree Nat)) := charge 64 (read width bits memberFuel fuel 1)

theorem extract_meaning {width : Nat} (bits fuel memberFuel : Nat) (records : List Entry)
    (state : StoredMachine.State Nat) (c : Cursor) (hm : Rep bits records state.base) (hc : Closed bits state.base)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hcell : PaperExtractionWordDomain.Cells bits state.base.certificate.heap) :
    let view := meaning (extract width bits fuel memberFuel) c records
    let out := PaperRecordingExtract.extract state fuel memberFuel
    view.answer=out.value ∧ view.records=records ∧ view.words≤out.words+448*out.requests ∧ view.calls≤7*out.requests := by
  have hp := read_meaning bits memberFuel fuel 1 records state.base c hm hc hw hsize (by omega) hcell
  rw [extract,meaning_charge]
  refine ⟨hp.1,hp.2.1,?_,hp.2.2.2⟩
  have hb := hp.2.2.1
  change (meaning (read width bits memberFuel fuel 1) c records).words+64≤
    (PaperRecordingExtract.read state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1).words+64+
      448*(PaperRecordingExtract.read state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1).requests
  omega

theorem extract_complete_units {width : Nat} (bits fuel memberFuel : Nat) (records : List Entry)
    (state : StoredMachine.State Nat) (c : Cursor) (hm : Rep bits records state.base) (hc : Closed bits state.base)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hcell : PaperExtractionWordDomain.Cells bits state.base.certificate.heap) :
    let view := meaning (extract width bits fuel memberFuel) c records
    view.words≤449*PaperVerifierMeter.units (PaperRecordingExtract.extract state fuel memberFuel) ∧
    view.calls≤7*PaperVerifierMeter.units (PaperRecordingExtract.extract state fuel memberFuel) := by
  have hp := extract_meaning bits fuel memberFuel records state c hm hc hw hsize hcell
  have hw' := hp.2.2.1;have hc' := hp.2.2.2
  unfold PaperVerifierMeter.units
  constructor <;> omega

end DynamicLexBFS.PaperExtractionWordRead
