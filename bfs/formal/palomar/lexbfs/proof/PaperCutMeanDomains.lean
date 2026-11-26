module
public import PaperCollapseMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: source-derived cut domains and the logical record envelope needed
to compose the accepted procedures. No future store or cost is assumed. -/
namespace DynamicLexBFS.PaperCutMeanDomains
open History CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram

theorem lookup_frame (bits : Nat) (before after : List Entry)
    (hf : PaperReclaimMeanBase.Frame bits before after) (tag owner field : Nat)
    (ht : tag≠7) (ho : owner<2^bits) (hs : field<2^bits) :
    lookup after (PaperWordKeys.pack bits tag owner field)=lookup before (PaperWordKeys.pack bits tag owner field) := by
  apply hf
  rintro ⟨p,f,hp,hf,he⟩
  exact PaperWordKeys.pack_tag_ne bits tag owner field 7 p f ho hs hp hf ht he

theorem partition_frame (bits : Nat) (before after : List Entry) (part : IndexedRefinement.State Nat)
    (hm : PaperOuterWordModel.Rep bits before part) (hsize : 7<2^bits)
    (hf : PaperReclaimMeanBase.Frame bits before after) : PaperOuterWordModel.Rep bits after part := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro dir v hv
    rw [lookup_frame bits before after hf (PaperIndexedWordModel.tag dir) 1 v
      (by cases dir <;> decide) (by omega) hv]
    exact hm.members.links dir v hv
  · intro v hv
    rw [lookup_frame bits before after hf 6 0 v (by decide) (Nat.two_pow_pos bits) hv]
    exact hm.members.owner v hv
  · intro dir v hv
    rw [lookup_frame bits before after hf (PaperIndexedWordModel.tag dir) 0 v
      (by cases dir <;> decide) (Nat.two_pow_pos bits) hv]
    exact hm.outer dir v hv

theorem cut_keys (bits T : Nat) (state : CertificateRecord.State Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (hv : CertificateRecord.Valid state shape) (hc : state.next<2^bits) :
    ∀ entry,entry∈StoredCut.cutCells cells T shape → entry.1<2^bits := by
  intro entry he
  rw [←StoredCutForest.roots_cells cells T shape] at he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  have hr := StoredCutForest.root_representation state cells T shape 0 0 hv.stored hv.ordered hv.bounded q hq
  exact Nat.lt_trans (hr.2.2.1 (root q) (root_member q)) hc

theorem cut_count (cells : Nat → List Nat) (T : Nat) (shape : Shape Nat) :
    (StoredCut.cutCells cells T shape).length≤((StoredCut.cutCells cells T shape).map Prod.snd).flatten.length := by
  have nonempty : ∀ C,C∈(StoredCut.cutCells cells T shape).map Prod.snd → C≠[] := by
    rw [StoredCut.cutCells_fringe]
    exact Completion.fringe_cells_nonempty _
  have h := IndexedSeed.group_count_le_mass ((StoredCut.cutCells cells T shape).map Prod.snd) nonempty
  simpa only [List.length_map] using h

theorem fringe_growth {width : Nat} (bits T : Nat) (input : List (Nat × Nat))
    (state : CertificateMachine.State Nat) (shape : Shape Nat) (cells : Nat → List Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : StoredExecutable.Supported state) (records : List Entry) (c : Cursor)
    (hf : PaperHashHistory.WellFormed width records) (hm : PaperMachineWord.Rep bits records state)
    (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ z,z∈input → z.1<2^bits ∧ z.2<2^bits) (hn : input.length<2^bits) :
    (meaning (PaperFringeMean.program width bits T input) c records).records.length≤
      records.length+128*(input.length+EventCharge.laterEvents T (interpret cells shape)+1) := by
  have support := StoredExecutable.forest_eq state shape T hv he hs
  have visits := (StoredCertificateWalk.walk_bound state.certificate shape cells T hv he (input.map Prod.snd)).2
  rw [←support] at visits
  simp only [List.length_map] at visits
  have spec := PaperFringeMean.correct (width:=width) bits T input state hs records c hm hc hmem hw hsize hT hx hn
  have growth := PaperTreeWordState.client_growth (PaperFringeMean.program width bits T input) c records hf
  have calls := spec.calls
  omega

end DynamicLexBFS.PaperCutMeanDomains
