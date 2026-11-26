module
public import PaperInitializerMemoSeed
public import PaperInitializerMemoSearch
public import PaperInitialSearchMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! The automatic initialized search derives empty memo scratch from fresh
seeding and composes preservation through actual root/continuation calls.
Input domains are the already accepted search domains; no future invariant
or traversal count is supplied. Necessary D3 initializer dependency. -/
namespace DynamicLexBFS.PaperInitializerMemoRun
open History Completion PaperVerifierMeter PaperBankProgram

theorem correct {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) (cursors : Cursors) (emptyCert : records .certificate=[]) (emptyDone : records .done=[])
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing) (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64)) :
    PaperPositionWordModel.Rep bits
      ((meaning (PaperInitialSearchRun.program width bits r V (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming)) records cursors).records .certificate) (fun _ => none) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let B := PaperInitialSearchFacts.volume graph V
  let initial := InitialState.start r V
  have numeric : 16*B+64<2^bits := PaperMemberWordModel.cell_bound bits _ wordRoom
  have size : 7<2^bits := by omega
  have countBound : V.length+1≤B := PaperInitialSearchFacts.count_bound graph V
  have degreeBound : (succ r).length+1≤B := PaperInitialSearchFacts.root_degree graph r V root
  have allLabels := PaperInitialSearchFacts.neighbor_labels bits E graph V hg support labels
  let a := meaning (PaperInitialSearchSeed.program width bits r V) records cursors
  have seeded := PaperInitialSearchSeed.correct (width:=width) bits r V graph records cursors emptyCert emptyDone outRep inRep hw size
    (labels r root) labels
  obtain ⟨source,front⟩ := InitialSearch.start_peek r V root unique
  have frontValue : (IndexedFront.peek initial.base.partition).1=some (source,r) := by rw [front]
  let b := meaning (PaperStoredSearchRead.peek width bits) a.records a.cursors
  have peek := PaperStoredSearchRead.peek_correct (width:=width) bits a.records a.cursors initial graph seeded.1 (by omega) size
  have afterPeek : PaperStoredSearchRead.Post bits b.records initial graph := by rw [peek.2.1];exact seeded.1
  have found : b.answer=some (source,r) := peek.1.trans frontValue
  have domains := peek.2.2.2.2 source r found
  have startBounds := PaperInitialSearchFacts.seed_counters r V
  have rootNode : initial.base.certificate.next+2*(succ r).length+4<2^bits := by
    have counter : initial.base.certificate.next≤4 := startBounds.1
    omega
  have rootSlot : PaperMemberWordModel.Cell bits (initial.base.nextSlot+(succ r).length+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by have counter : initial.base.nextSlot≤3 := startBounds.2;omega) wordRoom
  obtain ⟨outRows,outModel,_⟩ := hg.1
  obtain ⟨inRows,inModel,_⟩ := hg.2
  let next := (LeafMachine.advance succ initial source r 1).1
  let c := meaning (PaperStoredSearchAdvance.advance width bits initial.base.certificate.next initial.base.nextSlot source r 1
    (PaperRowWordModel.native graph.outgoing)) b.records b.cursors
  have advanced := PaperStoredSearchAdvance.advance_correct (width:=width) bits source r 1 b.records b.cursors initial graph outRows
    afterPeek outClosed outModel hw size domains.1 (PaperMemberWordModel.vertex_bound bits r (labels r root)) (by omega)
    allLabels rootNode rootSlot
  have growth := PaperStoredSearchAdvance.counters succ initial source r 1
  have tailWork := PaperInitialSearchFacts.tail_bound E r V graph hg root unique source frontValue
  have nodeBound : next.base.certificate.next≤initial.base.certificate.next+2*((succ r).length+1) := growth.1
  have slotBound : next.base.nextSlot≤initial.base.nextSlot+(succ r).length := growth.2
  let W := PaperStoredSearchWork.work succ pred r V.length 2 next
  have workBound : W≤B := tailWork
  have tailTime : 2+W<2^bits := by omega
  have tailNode : next.base.certificate.next+2*W+4<2^bits := by
    have counter : initial.base.certificate.next≤4 := startBounds.1
    omega
  have tailSlot : PaperMemberWordModel.Cell bits (next.base.nextSlot+W+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by have counter : initial.base.nextSlot≤3 := startBounds.2;omega) wordRoom
  let d := meaning (PaperStoredSearchWord.finish width bits r (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) V.length 2 next.base.certificate.next next.base.nextSlot) c.records c.cursors
  have finished := PaperStoredSearchWord.finish_correct (width:=width) bits r V.length 2 c.records c.cursors next graph outRows inRows
    advanced.1 outClosed inClosed outModel inModel hw size allLabels tailTime tailNode tailSlot
  have counted := PaperRecordingRecord.count_refines V
  have countEq : (PaperRecordingRecord.count V).value=V.length :=
    counted.1.trans (congrArg Prod.fst (GraphMeasure.count_correct_cost V))
  have countWords : (PaperRecordingRecord.count V).words≤128*V.length+64 := by
    have bound:=counted.2;unfold units at bound;omega
  have seededAnswer := seeded.2.1
  have peekAnswer := found
  have advancedAnswer := advanced.2.1
  dsimp only [a,b] at peekAnswer
  dsimp only [a,b,c] at advancedAnswer
  have normalized : meaning (PaperInitialSearchRun.program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      records cursors=⟨(r::d.answer.1,d.answer.2),d.records,d.cursors,
        a.words+(b.words+(c.words+(d.words+128)))+((PaperRecordingRecord.count V).words+128),a.calls+(b.calls+(c.calls+d.calls))⟩ := by
    simp only [PaperInitialSearchRun.program,meaning_charge,meaning_bind,countEq]
    try dsimp only
    rw [seededAnswer]
    try dsimp only
    rw [peekAnswer]
    simp only [meaning_bind]
    try dsimp only
    rw [advancedAnswer]
    all_goals rfl
  have initialMemo : PaperPositionWordModel.Rep bits (a.records .certificate) (fun _ => none) := by
    change PaperPositionWordModel.Rep bits
      (PaperRequestProgram.meaning (PaperRecordingWordSeed.create width bits r V) (cursors .certificate) (records .certificate)).records (fun _ => none)
    rw [emptyCert]
    exact PaperInitializerMemoSeed.create (width:=width) bits r V (cursors .certificate) hw size (labels r root) labels
  have before : PaperPositionWordModel.Rep bits (b.records .certificate) (fun _ => none) := by
    rw [peek.2.1];exact initialMemo
  have rootFrame := PaperInitializerMemoAdvance.advance (width:=width) bits source r 1 b.records b.cursors initial graph outRows
    afterPeek outClosed outModel hw size domains.1 (PaperMemberWordModel.vertex_bound bits r (labels r root)) (by omega)
    allLabels rootNode rootSlot
  have tailFrame := PaperInitializerMemoSearch.finish (width:=width) bits r V.length 2 c.records c.cursors next graph outRows inRows
    advanced.1 outClosed inClosed outModel inModel hw size allLabels tailTime tailNode tailSlot
  have complete := PaperIndexedWordFrame.keeps_trans _ (b.records .certificate) (c.records .certificate) _ rootFrame tailFrame
  rw [normalized]
  exact PaperRegistrationPart.memo_transport bits (b.records .certificate) (d.records .certificate) (fun _ => none) before complete

end DynamicLexBFS.PaperInitializerMemoRun
