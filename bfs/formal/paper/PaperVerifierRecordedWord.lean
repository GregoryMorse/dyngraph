module
public import PaperVerifierRecordedFinish

@[expose] public section

/-! One complete verifier: actual canonical recording, charged conversion,
simultaneous comparison, and complete candidate identity/map/residue checks. -/
namespace DynamicLexBFS.PaperVerifierRecordedWord
open History Completion PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierRecordedDomain

def check (width bits : Nat) (graph : PaperRecordingWordGraph.Graph) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) : Program width Bool :=
  charge 64 (bind (PaperRecordWordProgram.record width bits graph r V order) (fun built =>
    match built with
    | none => .halt false 64
    | some actual => PaperVerifierRecordedFinish.finish width bits actual V order C))

theorem check_correct {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) (c : Cursor)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits) :
    let view := meaning (check width bits graph r V order C) c []
    view.answer=(PaperRecordedVerifier.check succ r V order C).value ∧
      view.words≤16777216*volume E V order C ∧ view.calls≤131072*volume E V order C := by
  let first := meaning (PaperRecordWordProgram.record width bits graph r V order) c []
  have hm : 2*(V.length+Size.arcs E V+4)<2^bits := by unfold volume PaperVerifierCacheWord.volume at hmargin;omega
  have hp := PaperRecordWordProgram.record_correct bits graph E succ r V order c hr hn hc ho ha hs hg hw hv hm
  obtain ⟨actual,hactual,heq,hweight⟩ := hp.2.1
  have hv' : ∀ v,v∈V → v<2^bits := fun v he => PaperMemberWordModel.vertex_bound bits v (hv v he)
  have hfits := PaperVerifierReplayFields.canonical_fits bits E r V order actual hr hn ho hv'
    (by unfold volume PaperVerifierCacheWord.volume at hmargin;omega) heq
  have horder : ∀ v,v∈order → v<2^bits := fun v he => hv' v (PaperVerifierReplayFields.order_subset E r V order hr hn ho v he)
  have hsize : 2*(TreeCompare.weight actual+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue)<2^bits := by
    unfold volume at hmargin;omega
  have hf' := PaperVerifierRecordedFinish.finish_correct bits actual V order C first.records first.cursor hw (by omega) hfits hf hv' horder hsize
  have hsource : (PaperRecordingRecord.record succ r V order).value=some actual := hp.1.symm.trans hactual
  simp only [check,meaning_charge,meaning_bind,hactual]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierRecordedSource.check_value,hsource]
    exact hf'.1
  · change first.words+(meaning (PaperVerifierRecordedFinish.finish width bits actual V order C) first.cursor first.records).words+64≤16777216*volume E V order C
    have h1 : first.words≤8388608*(V.length+Size.arcs E V+1) := hp.2.2.1
    have h2 := hf'.2.1
    unfold volume;omega
  · change first.calls+(meaning (PaperVerifierRecordedFinish.finish width bits actual V order C) first.cursor first.records).calls≤131072*volume E V order C
    have h1 : first.calls≤65536*(V.length+Size.arcs E V+1) := hp.2.2.2
    have h2 := hf'.2.2
    unfold volume;omega

end DynamicLexBFS.PaperVerifierRecordedWord
