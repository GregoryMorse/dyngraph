module
public import PaperRecordWordSearch

@[expose] public section

/-! One executed canonical recorder: actual charged graph measurement,
initialized named search and source-valid heap/member extraction. -/
namespace DynamicLexBFS.PaperRecordWordProgram
open History Completion PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def record (width bits : Nat) (graph : PaperRecordingWordGraph.Graph) (r : Nat) (V order : List Nat) : Program width (Option (Tree Nat)) :=
  charge 64 (bind (PaperRecordWordMeasure.measure width graph V) (fun measured =>
    bind (PaperRecordingWordSearch.search width bits graph r V order) (fun found =>
      match found with
      | none => .halt none 64
      | some _ => PaperExtractionWordRead.extract width bits (2*(measured.1+measured.2)+3) measured.1)))

theorem record_correct {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (c : Cursor)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (hmargin : 2*(V.length+Size.arcs E V+4)<2^bits) :
    let view := meaning (record width bits graph r V order) c []
    view.answer=(PaperRecordingRecord.record succ r V order).value ∧
      (∃ actual,view.answer=some actual ∧ Equiv actual (History.run E 1 order (Size.initial r V)) ∧
        TreeCompare.weight actual≤3*V.length+2*Size.arcs E V+3) ∧
      view.words≤8388608*(V.length+Size.arcs E V+1) ∧
      view.calls≤65536*(V.length+Size.arcs E V+1) := by
  let first := meaning (PaperRecordingWordSearch.search width bits graph r V order) c []
  let tree := History.run E 1 order (Size.initial r V)
  let fuel := 2*(V.length+Size.arcs E V)+3
  have hbounds := PaperRecordWordDomain.paper_bounds E succ r V order hr hn hc ho ha hs
  have hrows := NamedInitial.row_work_arcs E succ V hn hc ha hs
  have hmeasure := PaperRecordWordMeasure.measure_meaning width bits graph succ V c [] hg hv
  obtain ⟨state,hsource,hmodel,hroot,hrep,hclosed,hanswer,hwords,hcalls⟩ :=
    PaperRecordWordSearch.search_paper bits graph E succ r V order c hr hn hc ho ha hs hg hw hv hmargin
  have hfirstWords : first.words≤4194304*(V.length+Size.arcs E V+1) := hwords
  have hfirstCalls : first.calls≤32768*(V.length+Size.arcs E V+1) := hcalls
  have hf : Size.nodes tree≤fuel := hbounds.2.2.1
  have hn' : (vertices tree).length≤V.length := Nat.le_of_eq hbounds.2.2.2
  have hnodes : Size.nodes tree≤2*(V.length+Size.arcs E V)+3 := hbounds.2.2.1
  have hvertices : (vertices tree).length=V.length := hbounds.2.2.2
  have hsize : 7<2^bits := by omega
  have hcell := PaperExtractionWordDomain.stored_model_cells bits state order tree hmodel hclosed
  have hx := PaperExtractionWordRead.extract_meaning bits fuel V.length first.records state first.cursor hrep hclosed hw hsize hcell
  obtain ⟨_,_,_,_,hxwords,hxcalls⟩ := PaperExtractionWordCorrect.extract_correct bits fuel V.length first.records state order tree first.cursor
    hmodel hroot hf hn' hrep hclosed hw hsize
  have hrecord : (PaperRecordingRecord.record succ r V order).value=(PaperRecordingExtract.extract state fuel V.length).value := by
    simp only [PaperRecordingRecord.record,PaperRecordWordMeasure.measure_source,hrows,hsource] <;> rfl
  obtain ⟨actual,hbuilt,heq,hweight,_⟩ := PaperRecordingRecord.record_correct_units E succ r V order hr hn hc ho ha hs
  simp only [record,meaning_charge,meaning_bind,hmeasure,hrows,hanswer]
  refine ⟨hx.1.trans hrecord.symm,⟨actual,(hx.1.trans hrecord.symm).trans hbuilt,heq,hweight⟩,?_,?_⟩
  · change (128*Size.arcs E V+320*V.length+64)+(first.words+
        (meaning (PaperExtractionWordRead.extract width bits fuel V.length) first.cursor first.records).words)+64≤
        8388608*(V.length+Size.arcs E V+1)
    change (meaning (PaperExtractionWordRead.extract width bits fuel V.length) first.cursor first.records).words≤
      524288*(Size.nodes tree+(vertices tree).length+1) at hxwords
    omega
  · change 0+(first.calls+(meaning (PaperExtractionWordRead.extract width bits fuel V.length) first.cursor first.records).calls)≤
      65536*(V.length+Size.arcs E V+1)
    change (meaning (PaperExtractionWordRead.extract width bits fuel V.length) first.cursor first.records).calls≤
      8192*(Size.nodes tree+(vertices tree).length+1) at hxcalls
    omega

end DynamicLexBFS.PaperRecordWordProgram
