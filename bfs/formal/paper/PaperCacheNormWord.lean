module
public import PaperCacheNormInstall

@[expose] public section

namespace DynamicLexBFS.PaperCacheNormWord
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def program (width bits fresh tip : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCertificateWord.read width bits tip) (fun found =>
    match found with
    | some ⟨parent,born,.cell slot⟩ =>
      if slot=0 then PaperCacheNormInstall.program width bits tip parent born fresh else .halt (fresh,tip) 64
    | _ => .halt (fresh,tip) 64))

structure Correct (bits : Nat) (records : List Entry) (view : View (Nat × Nat))
    (out : PaperStoredRegistration.Result Nat) : Prop where
  represented : PaperMachineWord.Rep bits view.records out.state.base
  closed : PaperMachineWord.Closed bits out.state.base
  answer : view.answer=(out.state.base.nextSlot,out.tip)
  words : view.words≤2048
  calls : view.calls≤16
  frame : PaperCacheNormInstall.Frame bits records view.records

theorem correct {width : Nat} (bits tip : Nat) (records : List Entry) (state : LeafMachine.State Nat) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records state.base) (hc : PaperMachineWord.Closed bits state.base)
    (ha : CertificateRecord.StoreBound state.base.certificate) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (htip : tip<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) :
    Correct bits records (meaning (program width bits state.base.nextSlot tip) c records) (PaperCacheNormalize.normalize state tip) := by
  have hr := PaperCertificateWord.read_meaning (width:=width) bits tip records state.base.certificate.heap c hm.certificate hw (by omega) htip
  let cursor := PaperCertificateWord.advance 7 c records.length
  cases hh : state.base.certificate.heap tip with
  | none =>
    simp only [program,meaning_charge,meaning_bind,hr,hh,meaning,PaperCacheNormalize.normalize]
    exact ⟨hm,hc,rfl,by change 576≤2048;decide,by change 7≤16;decide,PaperIndexedWordFrame.keeps_refl _ _⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | cell slot =>
      by_cases hz : slot=0
      · subst slot
        have hb := hc.certificate tip _ htip hh
        have hp : parent<2^bits := hb.2.1
        have ht : born<2^bits := hb.2.2.1
        have hi := PaperCacheNormInstall.correct bits tip parent born records state.base cursor hm hc hw hsize htip hp ht hslot
        have hs : (PaperCacheNormalize.normalize state tip).state=PaperCacheNormSource.replaced state tip parent born := by
          simp only [PaperCacheNormalize.normalize,hh,ite_true]
          exact PaperCacheNormSource.zero_state state tip parent born (PaperCacheNormSource.allocated_positive _ tip _ ha hh) hh
        have hv : meaning (program width bits state.base.nextSlot tip) c records=
            let a := meaning (PaperCacheNormInstall.program width bits tip parent born state.base.nextSlot) cursor records
            ⟨a.answer,a.records,a.cursor,448+a.words+64,7+a.calls⟩ := by
          simp only [program,meaning_charge,meaning_bind,hr,hh,ite_true]
          rfl
        rw [hv]
        refine ⟨?_,?_,?_,?_,?_,hi.frame⟩
        · rw [hs];exact hi.represented
        · rw [hs];exact hi.closed
        · rw [hs,PaperCacheNormSource.normalize_tip];exact hi.answer
        · have h := hi.words;dsimp only;omega
        · have h := hi.calls;dsimp only;omega
      · simp only [program,meaning_charge,meaning_bind,hr,hh,ite_eq_right hz,meaning]
        have hs : (PaperCacheNormalize.normalize state tip).state=state := by simp only [PaperCacheNormalize.normalize,hh,ite_eq_right hz]
        refine ⟨?_,?_,?_,by change 576≤2048;decide,by change 7≤16;decide,PaperIndexedWordFrame.keeps_refl _ _⟩
        · rw [hs];exact hm
        · rw [hs];exact hc
        · rw [hs,PaperCacheNormSource.normalize_tip]
    | done v time =>
      simp only [program,meaning_charge,meaning_bind,hr,hh,meaning,PaperCacheNormalize.normalize]
      exact ⟨hm,hc,rfl,by change 576≤2048;decide,by change 7≤16;decide,PaperIndexedWordFrame.keeps_refl _ _⟩
    | branch k time left right =>
      simp only [program,meaning_charge,meaning_bind,hr,hh,meaning,PaperCacheNormalize.normalize]
      exact ⟨hm,hc,rfl,by change 576≤2048;decide,by change 7≤16;decide,PaperIndexedWordFrame.keeps_refl _ _⟩

end DynamicLexBFS.PaperCacheNormWord
