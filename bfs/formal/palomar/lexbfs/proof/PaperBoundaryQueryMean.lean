module
public import PaperBoundaryQueryCorrect

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! The same reply-driven discovery has a retained-seed expected bound.
All queries preserve both logical dictionaries; only paid dictionary control
may change. This uses the already proved request-mean law, not an assumed
phase cost or a fresh independent dictionary layout. -/
namespace DynamicLexBFS.PaperBoundaryQuery
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperLeafFringeMean

theorem model_cell_closed (bits : Nat) (state : CollapseView.State Nat) (cells : Nat → List Nat)
    (shape : Shape Nat) (hm : CollapseView.Model state cells shape) (hn : state.nextNode<2^bits) :
    PaperCellMapWord.Closed bits state.stores.cell := by
  intro slot leaf _ he
  obtain ⟨ctx,hshape⟩ := CertificateCellMap.row_context shape slot leaf ((hm.cellMap slot leaf).mp he)
  have member : leaf∈handles shape := by
    rw [hshape]
    exact (mem_handles_plug ctx (.cell leaf slot) leaf).mpr (Or.inr (List.mem_singleton_self _))
  exact Nat.lt_trans (hm.stored.bounded leaf member) hn

theorem model_row_keys (bits : Nat) (state : CollapseView.State Nat) (cells : Nat → List Nat)
    (shape : Shape Nat) (hm : CollapseView.Model state cells shape) (hs : state.nextSlot<2^bits) :
    ∀ row,row∈CutContext.liveCells cells shape → row.1<2^bits := by
  intro row hr
  have member : row.1∈CertificateHeap.slots shape := (CutContext.live_keys_sublist cells shape).subset
    (List.mem_map.mpr ⟨row,hr,rfl⟩)
  exact Nat.lt_trans (hm.slotBound row.1 member) hs

def discover {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (pivot y time : Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result (Option ((Nat × MemberLists.CellEvent Nat) × List Nat) × Banks) :=
  let out := run seed (query width bits rows pivot y time) old.certificate
  ⟨(out.value.1,⟨out.value.2,old.done⟩),PaperVerifierMeter.units out+64,0⟩

theorem query_mean {width : Nat} (bits pivot y time : Nat) (rows : List (Nat × List Nat))
    (state : CollapseView.State Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperReclaimMeanBase.Rep bits records doneRecords state.stores)
    (hc : PaperCertificateWord.Closed bits state.stores.heap) (hmclosed : PaperCellMapWord.Closed bits state.stores.cell)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hrows : ∀ row,row∈rows → row.1<2^bits)
    (hroom : records.length+57<2^(width-2)) :
    ∃ nc,
      (∀ seed,Models seed records doneRecords nc dc (discover bits rows pivot y time seed (old seed)).value.2 ∧
        (discover bits rows pivot y time seed (old seed)).value.1=source state rows pivot y time) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (discover bits rows pivot y time seed (old seed)))≤
        33554432*((rows.map Prod.snd).flatten.length+rows.length+1)*PaperAffineHash.samples width := by
  let p := query width bits rows pivot y time
  let spec := meaning p cc records
  have correct := query_correct (width:=width) bits pivot y time rows state records cc hm.heap hm.cell hc hmclosed hw hsize hrows
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by have h : spec.calls≤57 := correct.calls_le;change records.length+spec.calls<2^(width-2);omega)
  refine ⟨spec.cursor,?_,?_⟩
  · intro seed
    have h := law.1 seed
    rw [correct.records_eq] at h
    exact ⟨⟨h.1,h.2.2,(hold seed).done,(hold seed).done_cursor⟩,h.2.1.trans correct.answer_eq⟩
  · have execution : (fun seed => PaperVerifierMeter.units (discover bits rows pivot y time seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate)+64) := by
      funext seed;rfl
    rw [execution,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have bound : spec.words+262144*(spec.calls+1)+64≤33554432*((rows.map Prod.snd).flatten.length+rows.length+1) := by
      have h1 : spec.words≤32768*((rows.map Prod.snd).flatten.length+rows.length+1) := correct.words_le
      have h2 : spec.calls≤57 := correct.calls_le
      omega
    have lm : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate))≤
        (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width := law.2
    have final : (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width+64*PaperAffineHash.samples width≤
        33554432*((rows.map Prod.snd).flatten.length+rows.length+1)*PaperAffineHash.samples width := by
      simpa only [Nat.add_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.le_trans (Nat.add_le_add_right lm _) final

theorem recorded_source (state : CollapseView.State Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre suffix : List Nat) (stored : Tree Nat)
    (hm : CollapseView.Model state cells shape)
    (hold : Equiv stored (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hcut : interpret cells shape=cut (pre.length+1) stored)
    (hy : y∈(fringe (cut (pre.length+1) stored)).flatten) :
    ∃ ctx fragment e,shape=plug ctx fragment ∧ interpret cells fragment=embed pivot (pre.length+1) e ∧
      BoundaryClassified.Event (E pivot) e ∧ y∈MemberLists.contents e ∧
      BoundaryContext.Separated pivot (pre.length+1) ctx ∧
      source state (CutContext.liveCells cells shape) pivot y (pre.length+1)=some ((root fragment,e),CertificateHeap.slots fragment) := by
  have classified : BoundaryClassified.Classified pivot (pre.length+1) (E pivot) (interpret cells shape) := by
    rw [hcut]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix stored hold
  obtain ⟨ctx,fragment,e,hshape,he,hevent,hmember,hsep,hfind,_⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y (pre.length+1) (E pivot) hm classified (by rw [hcut];exact hy)
  have slots := BoundarySlots.read_correct_cost state cells ctx fragment pivot (pre.length+1) e (hshape ▸ hm) he
  have found := (PaperBoundaryLocate.locate_refines state (CutContext.liveCells cells shape) pivot y (pre.length+1)).1
  have read := (PaperBoundaryLocate.slots_refines state (root fragment)).1
  exact ⟨ctx,fragment,e,hshape,he,hevent,hmember,hsep,
    by simp only [source,found,hfind,Option.map_some,read,slots.1]⟩

end DynamicLexBFS.PaperBoundaryQuery
