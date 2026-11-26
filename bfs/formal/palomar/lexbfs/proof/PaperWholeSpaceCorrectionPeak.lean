module
public import PaperWholeSpacePreparePeak
public import PaperWholeSpaceSurgeryPeak
public import PaperWholeSpaceBoundaryCorrect

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. Compose both banks' peak observations
through the whole actual correction. Native and scratch lifetimes are
separate summands of the enclosing call. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open Completion History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean
open PaperWholeSpaceOuterCallers PaperWholeSpaceFieldSupport PaperWholeSpaceMemberInventory PaperWholeSpaceGroupingTrace

theorem correction_banks_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (visited : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep visited shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records live : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records state) (closed : PaperMachineWord.Closed bits state)
    (doneRep : PaperPositionWordModel.Rep bits live visited) (doneClosed : PaperFringeMean.Closed bits visited)
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ v ∈ input,PaperMemberWordModel.Vertex bits v) (fits : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (room : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (doneRoom : live.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∀ seed, Within (128*(records.length+live.length+272*envelope+128))
      (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)) := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let supported : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let pending := StoredExecutable.prepare state visited T supported input
  let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have keptLength : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  have total : input.length+1≤envelope := by dsimp only [envelope]; omega
  have capacity : records.length+8192*envelope<2^(width-2) := room
  have slotWord : 2*(state.nextSlot+input.length+4)<2^bits := hslot
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have replay : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  have timeWord : kept.length<2^bits := by rw [keptLength]; exact hT
  have label (v) (member : v∈input) : v<2^bits := PaperMemberWordModel.vertex_bound bits v (labels v member)
  have preparationRoom : records.length+512*(input.length+EventCharge.laterEvents kept.length (interpret cells shape)+1)<2^(width-2) := by
    rw [keptLength]
    change records.length+512*envelope<2^(width-2)
    omega
  have prepPeak := prepare_banks_peak bits E r V kept suffix input state visited cells order shape hm hd hr hn valid replay hi
    records live cc dc old hold rep closed doneRep doneClosed memo heads owned legal hw size timeWord label fits
    (by omega) preparationRoom (by omega)
  have preparation := PaperWholeSpaceBoundaryProgram.prepare_inventory_with_agreement bits E r V kept suffix input
    state visited cells order shape hm hd hr hn valid replay hi records live cc dc old hold rep closed doneRep doneClosed
    memo heads owned legal canonical hw size timeWord label fits (by omega) preparationRoom (by omega)
  rw [keptLength] at prepPeak preparation
  obtain ⟨ar,ad,ac,adc,cutCells,cutShape,partition,postA,stableA,cut,growthA,doneA,_,_,_,_,_,_⟩ := preparation
  have growA : ar.length≤records.length+256*envelope := growthA
  let a := fun seed => PaperWholeSpaceBoundaryProgram.prepare bits T state.certificate.next state.nextSlot input seed (old seed)
  let afterA := fun seed => (a seed).value.banks
  have counters := PaperBoundaryCorrectMean.prepare_counters state visited T supported input
  have domains := PaperPreparedBoundary.pending_domains bits T state visited supported input cutCells cutShape
    (interpret cells shape) cut closed.counter (by omega)
  have node : pending.view.nextNode=state.certificate.next := counters.1
  have slot : pending.view.nextSlot=state.nextSlot+pending.rows.length := counters.2
  have count : pending.rows.length≤input.length := domains.2.2
  have cutWord : PaperMachineWord.Rep bits ar (CollapseView.join pending.view partition) :=
    ⟨stableA.owns.represented,stableA.stores.heap,stableA.stores.cell⟩
  have cutClosed : PaperMachineWord.Closed bits (CollapseView.join pending.view partition) :=
    ⟨stableA.owns.closed,stableA.owns.cells,stableA.heap,domains.1,by change pending.view.nextNode<2^bits; rw [node]; exact closed.counter,by
      change 2*pending.view.nextSlot<2^bits
      rw [slot]
      omega⟩
  have slotCut : PaperMemberWordModel.Cell bits (pending.view.nextSlot+2) := by
    change 2*(pending.view.nextSlot+2)<2^bits
    rw [slot]
    omega
  have nextCut : pending.view.nextNode+2<2^bits := by rw [node]; exact hnext
  have classified : BoundaryClassified.Classified pivot T (E pivot) (interpret cutCells cutShape) := by
    rw [cut.history]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix (interpret cells shape) he
  have active : y∈(fringe (interpret cutCells cutShape)).flatten := by
    have remaining := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape) hr hn (by simp [kept]) valid replay
    rw [keptLength] at remaining
    rw [cut.history]
    exact remaining.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨hy,hkeep⟩)
  let rows := CutContext.liveCells cutCells cutShape
  have rowsEq : pending.rows=rows := cut.rows
  have positive : ∀ c,c∈rows.map Prod.fst → 0<c := by rw [←rowsEq]; exact cut.positive
  have roomB : ar.length+64<2^(width-2) := by omega
  have roomD : ad.length+16<2^(width-2) := by omega
  have querySpec := PaperBoundaryQuery.query_correct (width:=width) bits pivot y T pending.rows pending.view
    ar ac stableA.stores.heap stableA.stores.cell stableA.heap domains.1 hw size domains.2.1
  obtain ⟨qc,postQuery,_⟩ := PaperBoundaryQuery.query_mean bits pivot y T pending.rows pending.view
    ar ad ac adc afterA (fun seed => (postA seed).1) stableA.stores stableA.heap domains.1 hw size domains.2.1 (by omega)
  let q := fun seed => PaperBoundaryQuery.discover bits pending.rows pivot y T seed (afterA seed)
  let afterQ := fun seed => (q seed).value.2
  obtain ⟨br,bd,bc,bdc,newCells,newShape,postB,stableB,assembled,_⟩ :=
    PaperBoundaryApplyMean.apply_mean bits pending.view partition cutCells cutShape ins pivot y T (E pivot)
      cut.model classified active ha positive ar ad qc adc afterQ (fun seed => (postQuery seed).1)
      cutWord cutClosed stableA.stores.done hw size nextCut slotCut hpivot hT roomB roomD
  let found := PaperBoundaryQuery.source pending.view rows pivot y T
  let b := fun seed => PaperBoundaryApplyMean.apply bits pending.view.nextNode pending.view.nextSlot rows
    ins pivot y T found seed (afterQ seed)
  let afterB := fun seed => (b seed).value.registers.banks
  let built := BoundaryAssemble.assemble pending.view rows ins pivot y T
  have oldMembers : (fringe (interpret cutCells cutShape)).flatten=input := by
    rw [←CutContext.live_cells_fringe,←cut.rows]
    exact cut.members
  have newMembers : (built.rows.map Prod.snd).flatten.Perm input := by
    have result := assembled.members
    rw [oldMembers] at result
    exact result
  have seedDomains := PaperBoundarySeedMean.assembled_domains bits built.state newCells newShape assembled.model
    stableB.closed.slot (fun v hv => labels v (newMembers.mem_iff.mp (by rw [assembled.rows,CutContext.live_cells_fringe]; exact hv)))
  have seedLabels : ∀ row ∈ built.rows,PaperMemberWordModel.Cell bits row.1 ∧ ∀ v ∈ row.2,PaperMemberWordModel.Vertex bits v := by
    rw [assembled.rows]
    exact seedDomains
  have rowCount : built.rows.length≤input.length := by
    have h := BoundaryProgram.rows_count built.rows (fun row member => by
      rw [assembled.rows] at member
      exact (CutContext.live_cell_contents newCells newShape row member).2)
    exact Nat.le_trans h (Nat.le_of_eq newMembers.length_eq)
  have rowMass : PaperRecordingStep.rowMass built.rows=input.length :=
    (PaperBoundarySeedMean.row_mass built.rows).trans newMembers.length_eq
  let reseed := PaperRecordingWordSeed.seedRows width bits built.rows
  have seedSpec := PaperRecordingWordSeed.seed_correct (width:=width) bits built.rows br (CollapseView.join built.state partition)
    bc stableB.represented stableB.closed hw size seedLabels
  have seedCalls : (meaning reseed bc br).calls≤16*input.length := by
    change (meaning (PaperRecordingWordSeed.seedRows width bits built.rows) bc br).calls≤16*input.length
    rw [seedSpec.2.2.2]
    change (PaperRecordingSeed.seedRows built.rows partition).requests≤16*input.length
    have requests := PaperWholeSpaceInitialSearch.seed_rows_requests built.rows partition
    rw [rowMass] at requests
    omega
  have growB : br.length≤ar.length+40 := stableB.certificate_length
  have doneB : bd.length≤ad.length := stableB.done_length
  have discover (seed) : PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks=q seed := by
    rw [(postA seed).2.1]
  have sourceReply (seed) : (q seed).value.1=found := by
    rw [(postQuery seed).2,rowsEq]
  have surg (seed) : PaperBoundaryApplyMean.apply bits state.certificate.next (a seed).value.nextSlot (a seed).value.rows
      ins pivot y T (q seed).value.1 seed (q seed).value.2=b seed := by
    rw [(postA seed).2.1,(postA seed).2.2,←node,rowsEq,sourceReply seed]
  change ∀ seed : PaperAffineHash.Seed width, Within (128*(records.length+live.length+272*envelope+128))
    (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed))
  intro seed
  change Within _ (prepare bits T state.certificate.next state.nextSlot input seed (old seed) ++
    certificate seed (PaperBoundaryQuery.query width bits (a seed).value.rows pivot y T) (afterA seed) ++
    (match (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.1 with
     | none => [resident (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.2]
     | some ((handle,event),_) => surgery bits state.certificate.next (a seed).value.nextSlot handle ins pivot y T event seed
        (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.2) ++
    certificate seed (PaperRecordingWordSeed.seedRows width bits
      (PaperBoundaryApplyMean.apply bits state.certificate.next (a seed).value.nextSlot (a seed).value.rows ins pivot y T
        (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.1 seed
        (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.2).value.rows)
      (PaperBoundaryApplyMean.apply bits state.certificate.next (a seed).value.nextSlot (a seed).value.rows ins pivot y T
        (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.1 seed
        (PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks).value.2).value.registers.banks)
  rw [discover seed,surg seed,(postB seed).2.1,sourceReply seed,(postA seed).2.1]
  simp only [List.append_assoc]
  apply within_append (within_mono (prepPeak seed) (by
    change 128*(records.length+live.length+170*envelope+16)≤_
    omega))
  apply within_append
  · intro point seen
    have peak := certificate_peak seed (afterA seed) _ ar ad ac adc (postA seed).1 (by omega)
      57 querySpec.calls_le (by omega) (by omega) point seen
    omega
  · apply within_append
    · rw [(postA seed).2.2,←node]
      have peak := apply_peak bits pending.view partition cutCells cutShape ins pivot y T (E pivot) cut.model
        classified active ha ar ad qc adc afterQ (fun seed => (postQuery seed).1) cutWord cutClosed stableA.stores.done
        hw size nextCut slotCut hpivot hT roomB roomD
      exact within_mono (peak seed) (by omega)
    · intro point seen
      change point ∈ certificate seed reseed (afterB seed) at seen
      have peak := certificate_peak seed (afterB seed) reseed br bd bc bdc (postB seed).1 (by omega)
        (16*input.length) seedCalls (by omega) (by omega) point seen
      omega

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
