module
public import PaperWholeSpaceCertificateDomain
public import PaperRegistrationEntry

@[expose] public section

set_option maxRecDepth 2048

/-! D4 / LEX:complexity:certificate_space. The ordinary lookup, cached tip
read and all registration branches preserve the domain of the actual
certificate bank. The next client may count every occupied key. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History CertificateHeap PaperBankProgram PaperWholeSpaceEntry

theorem branch_domain {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (hv : PaperMemberWordModel.Vertex bits v) (nodes : state.base.certificate.next+2<2^bits)
    (cell : ∀ p b slot, state.base.certificate.heap tip=some ⟨p,b,.cell slot⟩ →
      PaperMemberWordModel.Cell bits slot) :
    let p := PaperRegistrationEntry.branch width bits state.base.certificate.next state.base.nextSlot
      tip v (state.base.certificate.heap tip)
    CertificateFrame bits (records .certificate) ((meaning p records cursors).records .certificate) := by
  cases read : state.base.certificate.heap tip with
  | none =>
    simpa only [read,PaperRegistrationEntry.branch,meaning] using
      certificate_frame_refl bits (records .certificate)
  | some node =>
    obtain ⟨parent,born,kind⟩ := node
    cases kind with
    | branch ev time left right =>
      simpa only [read,PaperRegistrationEntry.branch,meaning] using
        certificate_frame_refl bits (records .certificate)
    | done w time =>
      have bounds := hc.certificate tip _ htip read
      simpa only [read,PaperRegistrationEntry.branch] using
        register_root_domain (width:=width) bits tip w time v state records cursors hm hc hw size htip
          bounds.2.2.2.1 bounds.2.2.2.2.1 hv nodes
    | cell slot =>
      simpa only [read,PaperRegistrationEntry.branch,meaning_bind,meaning_lift,meaning,put,ite_true] using
        register_part_domain (width:=width) bits slot v (records .certificate) state.base.partition
          (cursors .certificate) hm.partition hc.partition (by omega) size (cell parent born slot read) hv

theorem fresh_domain {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (hv : PaperMemberWordModel.Vertex bits v) (nodes : state.base.certificate.next+2<2^bits)
    (cell : ∀ p b slot, state.base.certificate.heap tip=some ⟨p,b,.cell slot⟩ →
      PaperMemberWordModel.Cell bits slot) :
    let p := PaperRegistrationEntry.fresh width bits state.base.certificate.next state.base.nextSlot tip v
    CertificateFrame bits (records .certificate) ((meaning p records cursors).records .certificate) := by
  let nc := put cursors .certificate (PaperCertificateWord.advance 7 (cursors .certificate) (records .certificate).length)
  have reply := PaperCertificateWord.read_meaning (width:=width) bits tip (records .certificate)
    state.base.certificate.heap (cursors .certificate) hm.certificate (by omega) (by omega) htip
  have frame := branch_domain (width:=width) bits tip v state records nc hm hc hw size htip hv nodes cell
  simpa only [PaperRegistrationEntry.fresh,meaning,reply,put_same,nc] using frame

theorem entry_certificate_frame {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r v : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (records : Records) (cursors : Cursors)
    (model : PaperStoredRegistration.Model E r V order state)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (hc : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodes : state.base.base.base.core.machine.base.certificate.next+2<2^bits) :
    let regs := PaperRegistrationEntry.payload state
    let p := PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v
    CertificateFrame bits (records .certificate) ((meaning p records cursors).records .certificate) := by
  let m := state.base.base.base.core.machine
  let first := meaning (PaperRegistrationEntry.probe width bits v) records cursors
  have checked := PaperRegistrationEntry.probe_correct bits v m records cursors hm hc hd hw size hv
  have recordsEq : first.records=records := checked.1
  have answerEq : first.answer=PaperEndpointRegistration.tracked m v := checked.2.1
  have domain := PaperRegistrationDomain.cache_domains bits E r V order state model hc
  have foot := fresh_domain (width:=width) bits state.tip v m records first.cursors hm hc
    hw size domain.1 hv nodes domain.2
  simp only [PaperRegistrationEntry.payload,PaperRegistrationRoot.registers,PaperRegistrationEntry.program,meaning_bind]
  change CertificateFrame bits (records .certificate)
    ((meaning (if first.answer then _ else _) first.records first.cursors).records .certificate)
  rw [recordsEq,answerEq]
  cases PaperEndpointRegistration.tracked m v
  · simpa only [Bool.false_eq_true,ite_false,meaning_bind,meaning] using foot
  · simpa only [ite_true,meaning] using certificate_frame_refl bits (records .certificate)
theorem entry_domain {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r v : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (records : Records) (cursors : Cursors)
    (model : PaperStoredRegistration.Model E r V order state)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (hc : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodes : state.base.base.base.core.machine.base.certificate.next+2<2^bits)
    (only : OnlyCertificate bits (records .certificate)) :
    let regs := PaperRegistrationEntry.payload state
    let p := PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v
    OnlyCertificate bits ((meaning p records cursors).records .certificate) := by
  have frame := entry_certificate_frame (width:=width) bits E r v V order state records cursors model hm hc hd hw size hv nodes
  exact keeps_certificate_domain bits (records .certificate) _ only frame


end DynamicLexBFS.PaperWholeSpaceRegister
