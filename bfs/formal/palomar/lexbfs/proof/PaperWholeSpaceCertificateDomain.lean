module
public import PaperWholeSpaceCertificateEdits
public import PaperRegistrationRoot

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. A certificate-bank write may
affect one of the known key families. All other lookups are framed. These
lemmas reuse the indexed-list, node and map clients' existing write laws. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperWordKeys PaperWordStore
open PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperMemberWordModel PaperMemberWordLinks PaperIndexedWordTransport

theorem register_part_domain {width : Nat} (bits slot v : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : Cell bits slot) (hv : Vertex bits v) :
    CertificateFrame bits records (meaning (PaperRegistrationPart.program width bits slot v) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (PaperRegistrationPart.member width bits slot v) start records
  have empty := PaperMemberWordEmpty.meaning_correct bits slot records state.members c hm.members hw (by omega) hs
  have val : ∀ n,some slot=some n → Cell bits n := by intro n eq;cases eq;exact hs
  have modified := PaperRegistrationPart.member_correct bits slot v records state.members start hm.members hc.members hw size hs hv
  have first : CertificateFrame bits records a.records :=
    member_domain (width:=width) bits .insert (IndexedCells.sentinel (α:=Nat) slot) (IndexedCells.member v)
      v (some slot) records state.members start hm.members hc.members hw (by omega) hs hv hv val
  have mid := PaperOuterWordModel.outer_of_keeps bits records a.records state.outer hm.outer modified.outer
  have last := outer_domain bits 0 slot .insert a.records state.outer a.cursor mid hc.outer
    hw (Nat.two_pow_pos bits) (cell_bound bits slot hs)
  have answer : (PaperRecordingCells.emptyCell state.members slot).value = true ∨
      (PaperRecordingCells.emptyCell state.members slot).value = false := by
    cases (PaperRecordingCells.emptyCell state.members slot).value <;> simp
  rcases answer with guard | guard
  · simp only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guard,ite_true]
    exact keeps_trans (fun q => ¬ CertificateKey bits q) records a.records _ first last
  · simp only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guard,Bool.false_eq_true,ite_false,meaning]
    exact first

theorem register_root_domain {width : Nat} (bits tip w time v : Nat) (state : LeafMachine.State Nat)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (htip : tip<2^bits) (hwv : w<2^bits) (htime : time<2^bits) (hv : Vertex bits v)
    (hnext : state.base.certificate.next+2<2^bits) :
    let p := PaperRegistrationRoot.program width bits state.base.certificate.next state.base.nextSlot tip w time v
    CertificateFrame bits (records .certificate) ((PaperBankProgram.meaning p records cursors).records .certificate) := by
  let next := state.base.certificate.next
  let slot := state.base.nextSlot
  let a := meaning (PaperRegistrationPart.program width bits slot v) (cursors .certificate) (records .certificate)
  let b := meaning (PaperCertificateWord.fork width bits next tip .root 0 (.done w time) (.cell slot)) a.cursor a.records
  let d := meaning (PaperCellMapWord.write width bits slot (some (next+1))) b.cursor b.records
  have before := PaperRegistrationPart.correct (width:=width) bits slot v (records .certificate)
    state.base.partition (cursors .certificate) hm.partition hc.partition hc.cells (by omega) size hc.slot hv
  have fst := register_part_domain (width:=width) bits slot v (records .certificate) state.base.partition
    (cursors .certificate) hm.partition hc.partition (by omega) size hc.slot hv
  let grow := PaperRegistrationProgram.partition state.base.partition slot v
  have mid := PaperMachineWord.part_model bits (records .certificate) state.base a grow.value hm hc size
    before.represented before.closed before.cells before.frame
  have bound := cell_bound bits slot hc.slot
  have node := PaperCertificateWord.fork_correct (width:=width) bits tip .root 0 (.done w time) (.cell slot)
    a.records state.base.certificate a.cursor mid.1.certificate mid.2.certificate (by omega) (by omega)
    htip hnext (Nat.two_pow_pos bits) True.intro ⟨hwv,htime⟩ bound
  have snd := node_domain bits a.records b.records size node.frame
  have val : ∀ n,some (next+1)=some n → n<2^bits := by
    intro n eq
    cases eq
    change state.base.certificate.next+1<2^bits
    omega
  have last := map_domain (width:=width) bits slot (some (next+1)) b.records b.cursor (by omega) size bound val
  have combined : CertificateFrame bits (records .certificate) d.records :=
    keeps_trans _ _ a.records d.records fst (keeps_trans _ a.records b.records d.records snd last)
  simp only [PaperRegistrationRoot.program,PaperBankProgram.meaning_bind,PaperBankProgram.meaning_lift,
    PaperBankProgram.meaning,PaperBankProgram.put,ite_true,
    show PaperBankProgram.Bank.certificate ≠ .done by decide,ite_false]
  exact combined

end DynamicLexBFS.PaperWholeSpaceEntry
