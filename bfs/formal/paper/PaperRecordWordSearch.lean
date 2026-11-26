module
public import PaperRecordWordDomain

@[expose] public section

namespace DynamicLexBFS.PaperRecordWordSearch
open History Completion PaperHashBuckets PaperLinearCursor PaperRequestProgram

theorem search_paper {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (c : Cursor)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (hmargin : 2*(V.length+Size.arcs E V+4)<2^bits) :
    let view := meaning (PaperRecordingWordSearch.search width bits graph r V order) c []
    ∃ state,(PaperRecordingRun.search succ r V order).value=some state ∧
      StoredMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
      RootHeader.Safe state.base.certificate 1 ∧
      PaperMachineWord.Rep bits view.records state.base ∧ PaperMachineWord.Closed bits state.base ∧
      view.answer=some (state.base.certificate.next,state.base.nextSlot) ∧
      view.words≤4194304*(V.length+Size.arcs E V+1) ∧
      view.calls≤32768*(V.length+Size.arcs E V+1) := by
  have hb := PaperRecordWordDomain.paper_bounds E succ r V order hr hn hc ho ha hs
  have horder : ∀ v,v∈order → PaperMemberWordModel.Vertex bits v := by
    intro v hv'
    exact hv v (reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv'))
  have htime : 1+order.length<2^bits := by omega
  have hnext : 2*(order.length+NamedReplay.rowWork succ order)+8<2^bits := by omega
  have hslot : PaperMemberWordModel.Cell bits (NamedReplay.rowWork succ order+4) := by
    simp only [PaperMemberWordModel.Cell,PaperMemberWordModel.cellCode,IndexedCells.sentinel,PaperIndexedWordTransport.encode]
    omega
  have hp := PaperRecordingWordSearch.search_correct bits graph succ r V order c hg hw (by omega) (hv r hr) hv horder htime hnext hslot
  obtain ⟨state,he,hm,hroot⟩ := PaperRecordWordDomain.source_model E succ r V order hr hn ho ha hs
  have hmodel := hp.1
  rw [he] at hmodel
  simp only [Option.map_some,PaperRecordingWordStep.Model] at hmodel
  refine ⟨state,he,hm,hroot,hmodel.1,hmodel.2.1,hmodel.2.2,?_,?_⟩
  · have h := hp.2.1;omega
  · have h := hp.2.2;omega

end DynamicLexBFS.PaperRecordWordSearch
