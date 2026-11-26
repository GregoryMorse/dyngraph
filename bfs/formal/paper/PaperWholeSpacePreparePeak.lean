module
public import PaperWholeSpaceCollectPeak
public import PaperWholeSpaceBoundaryPrepare

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! LEX:complexity:certificate_space. All prepared-bank observations use the
same reconstruction, release and collection returns that are consumed by
boundary discovery. The graph/certificate shape bounds count the group
handles before the program starts. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean
open PaperWholeSpaceOuterCallers PaperWholeSpaceFieldSupport PaperWholeSpaceGroupingTrace

theorem prepare_banks_peak {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (visited : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape) (leavesModel : CertificateLeafMap.Rep visited shape)
    (root : r∈V) (unique : V.Nodup) (valid : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (history : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (shapeInput : input=suffix++(fringe (interpret cells shape)).flatten)
    (records live : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records state) (closed : PaperMachineWord.Closed bits state)
    (doneRep : PaperPositionWordModel.Rep bits live visited) (doneClosed : PaperFringeMean.Closed bits visited)
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records) (legal : NoUnused bits records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (time : pre.length<2^bits)
    (labels : ∀ v ∈ input,v<2^bits) (fit : input.length<2^bits)
    (slots : state.nextSlot+input.length<2^bits)
    (room : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (doneRoom : live.length+16<2^(width-2)) :
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∀ seed, Within (128*(records.length+live.length+170*envelope+16))
      (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)) := by
  let supported : StoredExecutable.Supported state := ⟨shape,model.certificate,model.footprint⟩
  let groups := (StoredExecutable.reconstruct state visited pre.length supported input).cells
  let view := CollapseView.ofMachine state visited
  let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
  have reconstructed := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state visited cells order shape
    model leavesModel root unique valid history shapeInput
  have groupEq : groups=StoredCut.cutCells cells pre.length shape := reconstructed.1
  obtain ⟨nextCells,nextShape,prepared⟩ := CutPending.prepare_correct_cost E r V pre suffix input state visited
    cells order shape model leavesModel root unique valid history shapeInput
  have mass : (groups.map Prod.snd).flatten.length=input.length := by
    have result := prepared.members
    change ((CutCollect.execute groups view).rows.map Prod.snd).flatten=input at result
    rw [CutCollect.rows_values] at result
    exact congrArg List.length result
  have count : groups.length≤input.length := by
    have h := PaperCutMeanDomains.cut_count cells pre.length shape
    rw [←groupEq,mass] at h
    exact h
  have keys : ∀ row ∈ groups,row.1<2^bits := by
    intro row member
    apply PaperCutMeanDomains.cut_keys bits pre.length state.certificate cells shape model.certificate closed.counter row
    rw [←groupEq]
    exact member
  let a := fun seed => PaperLeafFringeMean.reconstruct bits pre.length input seed (old seed)
  have capacity : records.length+512*envelope<2^(width-2) := room
  have reconstructionRoom : records.length+256*envelope<2^(width-2) := by omega
  have readRoom : live.length+1<2^(width-2) := by omega
  obtain ⟨ar,ac,ad,returnA,repA,_,growth,_⟩ := PaperPrepareMean.reconstruction_mean_growth bits pre.length
    input state visited shape cells model.certificate model.footprint supported records live cc dc old hold rep closed
    doneRep doneClosed memo hw size time labels fit reconstructionRoom readRoom
  have lengthA : ar.length≤records.length+128*envelope := growth
  have inputBound : input.length+1≤envelope := by dsimp only [envelope]; omega
  have frame := PaperWholeSpaceFringeReset.reconstruct_frame (width:=width) bits pre.length input state visited shape
    cells model.certificate model.footprint supported records live ar cc dc old hold rep closed doneRep doneClosed
    memo heads hw size time labels fit reconstructionRoom readRoom (fun seed => (returnA seed).1.certificate)
  have ownedA := support_frame bits (0::order) records ar owned (fun q _ => frame q)
  have legalA := keep_tagged bits records ar legal (fun q _ => frame q)
  have answers (seed) : (a seed).value.1=groups := (returnA seed).2.trans
    (PaperStoredComposition.reconstruct_refines state visited pre.length supported input).1
  let client := PaperWholeSpaceOuterDrain.program width bits input
  let drained := fun seed => run seed client (a seed).value.2.certificate
  let b := fun seed => (⟨(drained seed).value.2,(a seed).value.2.done⟩ : Banks)
  let viewB := meaning client ac ar
  obtain ⟨returnB,⟨partition,_,_,repB,closedB,_⟩,_,calls,_⟩ :=
    PaperWholeSpaceCutDrain.cut_drain_with_agreement (width:=width) bits suffix input state cells order shape
      model shapeInput ar ac (fun seed => (a seed).value.2.certificate) (fun seed => (returnA seed).1.certificate)
      (fun seed => (returnA seed).1.certificate_cursor) repA closed ownedA legalA (by omega) size (by omega)
  have requests : (meaning client ac ar).calls≤34*input.length := calls
  have sizeB : viewB.records.length≤ar.length+(meaning client ac ar).calls :=
    PaperTreeWordState.client_growth client ac ar (returnA (PaperAffineHash.sample width 0 0)).1.certificate.words
  have modelB (seed) : Models seed viewB.records live viewB.cursor ad (b seed) :=
    ⟨(returnB seed).1,(returnB seed).2,(returnA seed).1.done,(returnA seed).1.done_cursor⟩
  change ∀ seed : PaperAffineHash.Seed width, Within (128*(records.length+live.length+170*envelope+16))
    (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed))
  intro seed
  change Within _ (reconstruct bits pre.length input seed (old seed) ++
    certificate seed client (a seed).value.2 ++
    collect bits state.certificate.next (a seed).value.1 state.nextSlot seed (b seed))
  rw [answers seed]
  simp only [List.append_assoc]
  apply within_append
  · intro point member
    have peak := reconstruct_peak bits pre.length input state visited shape cells model.certificate model.footprint
      supported records live cc dc old hold rep closed doneRep doneClosed memo hw size time labels fit
      reconstructionRoom readRoom seed point member
    change point≤128*(records.length+live.length+128*envelope+4) at peak
    omega
  · apply within_append
    · intro point member
      have peak := certificate_peak seed (a seed).value.2 client ar live ac ad (returnA seed).1
        (by omega) (34*input.length) requests (by omega) (by omega) point member
      omega
    · have peak := collect_peak bits groups view viewB.records live viewB.cursor ad b modelB
        ⟨repB.certificate,repB.map,doneRep⟩ closedB.certificate hw size keys
        (by change state.nextSlot+groups.length<2^bits; omega) (by omega) doneRoom seed
      exact within_mono peak (by omega)

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
