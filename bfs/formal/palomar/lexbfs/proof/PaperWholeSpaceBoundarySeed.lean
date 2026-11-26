module
public import PaperWholeSpaceInitialSearchMeter
public import PaperBoundaryCorrectMean
public import PaperWholeSpaceDictionaryProgram

@[expose] public section

set_option maxHeartbeats 1000000

/-! LEX:lem:correction and S04.space. The existing named reseed installs
the corrected ordered rows in the actually emptied partition. Count
the carried certificate fields and observe every request and resize. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperLeafFringeMean PaperWholeSpaceOuterCallers PaperWholeSpaceMemberInventory
open PaperWholeSpaceFieldSupport PaperVerifierMeter

theorem reseed_inventory {width : Nat} (bits : Nat) (V : List Nat)
    (built : BoundaryLocal.Output Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (shape : Shape Nat) (model : CollapseView.Model built.state cells shape)
    (empty : IndexedRefinement.Valid partition (fun _ => []) [])
    (rows : built.rows=CutContext.liveCells cells shape)
    (positive : ∀ c ∈ built.rows.map Prod.fst,0<c)
    (registered : History.vertices (interpret cells shape) ⊆ V)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (word : PaperMachineWord.Rep bits records (CollapseView.join built.state partition))
    (closed : PaperMachineWord.Closed bits (CollapseView.join built.state partition))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 [0] records)
    (canonical : Canonical bits V records) (legal : NoUnused bits records)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ row ∈ built.rows,PaperMemberWordModel.Cell bits row.1 ∧
      ∀ v ∈ row.2,PaperMemberWordModel.Vertex bits v)
    (room : records.length+11*PaperRecordingStep.rowMass built.rows+5*built.rows.length<2^(width-2)) :
    let final := BoundarySeed.seed built partition
    let p := PaperRecordingWordSeed.seedRows width bits built.rows
    let view := meaning p cc records
    let bound := 11*PaperRecordingStep.rowMass built.rows+5*built.rows.length
    CertificateMachine.Model final.state cells (built.rows.map Prod.fst) shape ∧
      PaperMachineWord.Rep bits view.records final.state ∧ PaperMachineWord.Closed bits final.state ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: built.rows.map Prod.fst) view.records ∧
      NoUnused bits view.records ∧ Canonical bits V view.records ∧
      ((view.records.map Prod.fst).filter (fun q => @decide
        (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
        (Classical.propDecidable _))).length≤
        12*(CertificateFootprint.allocated final.state.certificate).length+3*V.length+2 ∧
      view.calls≤bound ∧
      (∀ seed,Models seed view.records doneRecords view.cursor dc (PaperBoundarySeedMean.seed bits built.rows seed (old seed)).value) ∧
      (∀ seed point,point∈PaperWholeSpaceDictionary.programPoints seed p (old seed).certificate →
        point≤128*(records.length+bound+1)) := by
  let state := CollapseView.join built.state partition
  let final := BoundarySeed.seed built partition
  let p := PaperRecordingWordSeed.seedRows width bits built.rows
  let view := meaning p cc records
  let bound := 11*PaperRecordingStep.rowMass built.rows+5*built.rows.length
  have checked := BoundarySeed.seed_correct_cost built partition cells shape model empty rows positive
  have same : PaperRecordingWordSeed.seeded built.rows state=final.state :=
    PaperBoundaryCorrectMean.seeded_state built partition
  have runSpec := PaperRecordingWordSeed.seed_correct (width:=width) bits built.rows records state cc word closed hw size labels
  have distinct : (0 :: ([] ++ built.rows.map Prod.fst)).Nodup := by
    rw [List.nil_append,List.nodup_cons]
    refine ⟨fun mem => Nat.lt_irrefl 0 (positive 0 mem),?_⟩
    rw [rows]
    exact (CutContext.live_keys_sublist cells shape).nodup model.slotsUnique
  have ownedSeed := seed_owns (width:=width) bits built.rows [] records state cc
    ⟨word.partition,closed.partition,closed.cells,empty.outer,owned⟩ (by omega) (by omega) labels distinct
  have belongs : ∀ row ∈ built.rows,row.2 ⊆ V := by
    intro row member v hv
    have rowIn := List.mem_flatten.mpr ⟨row.2,List.mem_map.mpr ⟨row,member,rfl⟩,hv⟩
    rw [rows,CutContext.live_cells_fringe] at rowIn
    exact registered ((HistoryLinear.fringe_sublist (interpret cells shape)).subset rowIn)
  have canon := PaperWholeSpaceInitialFields.seed_members (width:=width) bits V built.rows records state cc
    word.partition closed.partition (by omega) (by omega) labels belongs canonical
  have frame := PaperWholeSpaceInitialFields.seed_tagged_frame (width:=width) bits built.rows records state.partition cc
    word.partition closed.partition (by omega) (by omega) labels
  have allowed := keep_tagged bits records view.records legal frame
  have rep : PaperMachineWord.Rep bits view.records final.state := same ▸ runSpec.1
  have closedOut : PaperMachineWord.Closed bits final.state := same ▸ runSpec.2.1
  have ownedOut : PaperWholeSpaceListRelease.Owned bits 0 (0 :: built.rows.map Prod.fst) view.records :=
    ownedSeed.supported
  let sample := PaperAffineHash.sample width 0 0
  have wf := meaning_wellFormed p cc records (hold sample).certificate.words
  have entries := PaperWholeSpaceSweep.union_inventory bits V view.records final.state cells
    (built.rows.map Prod.fst) shape checked.1 rep wf allowed ownedOut registered canon
  have requests : view.calls≤bound := by
    change (meaning p cc records).calls≤bound
    rw [runSpec.2.2.2]
    exact PaperWholeSpaceInitialSearch.seed_rows_requests built.rows partition
  have capacity : records.length+(meaning p cc records).calls<2^(width-2) := by
    change records.length+view.calls<2^(width-2)
    dsimp only [bound] at requests
    omega
  have actual := PaperRequestMean.correct_mean (by omega : 2≤width) p
    (fun seed => (old seed).certificate) cc records (fun seed => (hold seed).certificate)
    (fun seed => (hold seed).certificate_cursor) capacity
  refine ⟨checked.1,rep,closedOut,ownedOut,allowed,canon,entries,requests,?_,?_⟩
  · intro seed
    exact ⟨(actual.1 seed).1,(actual.1 seed).2.2,(hold seed).done,(hold seed).done_cursor⟩
  · intro seed point atPoint
    have nativeRoom : records.length+(meaning p (old seed).certificate.cursor records).calls<2^(width-2) := by
      rw [(hold seed).certificate_cursor]
      exact capacity
    have peak := PaperWholeSpaceDictionaryProgram.program_bound (by omega) seed p
      (old seed).certificate records (hold seed).certificate nativeRoom point atPoint
    rw [(hold seed).certificate_cursor] at peak
    change point≤128*(records.length+view.calls+1) at peak
    change point≤128*(records.length+bound+1)
    omega

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
