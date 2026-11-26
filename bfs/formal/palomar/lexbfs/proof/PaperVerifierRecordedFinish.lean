module
public import PaperVerifierRecordedDomain
public import PaperVerifierRecordedSource

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRecordedFinish
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierRecordedDomain

def finish (width bits : Nat) (actual : Tree Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) : Program width Bool :=
  let converted := PaperVerifierCandidate.convert C.tree
  charge (converted.words+64) (bind (PaperVerifierWordCompare.compare width bits 0 0 actual converted.value) (fun equal =>
    bind (PaperVerifierCacheWord.check width bits 0 V order C.tree C.leaf C.rest C.residue) (fun cached =>
      .halt (equal && cached) 0)))

theorem finish_correct {width : Nat} (bits : Nat) (actual : Tree Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (ha : PaperVerifierWordCompare.Fits bits actual) (hf : InputFits width bits C)
    (hv : ∀ v,v∈V → v<2^bits) (ho : ∀ v,v∈order → v<2^bits)
    (hsize : 2*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue)<2^bits) :
    let view := meaning (finish width bits actual V order C) c records
    view.answer=(PaperVerifierSurface.finish (some actual) V order C).value ∧
      view.words≤65536*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue) ∧
      view.calls≤128*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue) := by
  let first := meaning (PaperVerifierWordCompare.compare width bits 0 0 actual (CandidateTree.forget C.tree)) c records
  let second := meaning (PaperVerifierCacheWord.check width bits 0 V order C.tree C.leaf C.rest C.residue) first.cursor first.records
  have hcompSize : TreeCompare.weight actual+TreeCompare.weight (CandidateTree.forget C.tree)<2^bits := by
    unfold PaperVerifierCacheWord.volume at hsize;omega
  have hcacheSize : 2*TreeCompare.weight (CandidateTree.forget C.tree)+V.length+order.length+C.leaf.length+C.rest.length+C.residue.length+1<2^bits := by
    unfold PaperVerifierCacheWord.volume at hsize;omega
  have hc := PaperVerifierWordCompare.compare_meaning (width:=width) bits 0 0 actual (CandidateTree.forget C.tree) records c
    (by omega) (by decide) (Nat.two_pow_pos bits) ha hf.1 hcompSize
  have hp := PaperVerifierCacheWord.check_correct (width:=width) bits 0 V order C.tree C.leaf C.rest C.residue first.records first.cursor
    (by omega) hb (by decide) (population_fits bits C.tree hf.1 hf.2.1) hv ho hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 hcacheSize
  have hconvert := (PaperVerifierCandidate.convert_refines C.tree).2
  unfold PaperVerifierMeter.units at hconvert
  rw [PaperVerifierRecordedSource.convert_requests,Nat.add_zero] at hconvert
  simp only [finish,(PaperVerifierCandidate.convert_refines C.tree).1,meaning_charge,meaning_bind,meaning]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierRecordedSource.finish_value]
    change (first.answer && second.answer)=_
    rw [hc.1,hp.1]
  · change first.words+(second.words+0)+((PaperVerifierCandidate.convert C.tree).words+64)≤
      65536*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue)
    have h1 : first.words≤2048*(TreeCompare.weight actual+TreeCompare.weight (CandidateTree.forget C.tree)) := hc.2.1
    have h2 : second.words≤16384*PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue := hp.2.1
    unfold PaperVerifierCacheWord.volume at *;omega
  · change first.calls+(second.calls+0)≤128*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue)
    have h1 : first.calls≤8*(TreeCompare.weight actual+TreeCompare.weight (CandidateTree.forget C.tree)) := hc.2.2
    have h2 : second.calls≤64*PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue := hp.2.2
    unfold PaperVerifierCacheWord.volume at *;omega

end DynamicLexBFS.PaperVerifierRecordedFinish
