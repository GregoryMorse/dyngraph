module
public import PaperPositionWordProgram
public import PaperActiveSuffixEntry

@[expose] public section

/-! D2 / S03.maintenance and S04.expectation, necessary for
LEX:thm:complexity and LEX:complexity:probability. Execute the existing
deferred position writes, handle-list edits and bounded rank-array loops.
Handle next/prev fields are word-RAM fields, not a new dictionary encoding.
The returned position bank is retained for the subsequent suffix call. -/
namespace DynamicLexBFS.PaperDeferredOrderMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperVerifierMeter

def links (old : OrderLinks.Store Nat) (pivot : Nat) (xs : List Nat) : Result (OrderLinks.Store Nat) :=
  let cut := PaperActiveOrder.cut old pivot
  let appended := PaperActiveOrder.append cut.value xs
  ⟨appended.value,units cut+units appended+64,0⟩

theorem links_correct (old : OrderLinks.Store Nat) (pivot : Nat) (xs : List Nat) :
    (links old pivot xs).value=(OrderLinks.replace old pivot xs).1 ∧
    units (links old pivot xs)≤2048*(xs.length+1) := by
  have hc := PaperActiveOrder.cut_refines old pivot
  have ha := PaperActiveOrder.append_refines (PaperActiveOrder.cut old pivot).value xs
  have count := OrderLinks.append_charge (PaperActiveOrder.cut old pivot).value xs
  refine ⟨?_,?_⟩
  · change (PaperActiveOrder.append (PaperActiveOrder.cut old pivot).value xs).value=_
    rw [ha.1,hc.1]
    rfl
  simp only [links,units] at *
  omega

theorem writes_mean {width : Nat} (bits T : Nat) (xs : List Nat)
    (position : PositionStore.Store Nat) (positions : List Entry) (pc : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) positions)
    (hc : ∀ seed,(old seed).cursor=pc) (hr : PaperPositionWordModel.Rep bits positions position)
    (hw : 2*bits+2≤width) (hx : ∀ v,v∈xs → v<2^bits)
    (ht : T+1+xs.length≤2^width) (room : positions.length+xs.length<2^(width-2)) :
    let spec := meaning (PaperPositionWordProgram.finish width bits T xs []) pc positions
    spec.records.length≤positions.length+xs.length ∧
    PaperPositionWordModel.Rep bits spec.records (PositionStore.writeFrom position (T+1) xs).1 ∧
    (∀ seed,PaperLinearDictionary.Model seed
      (run seed (PaperPositionWordProgram.finish width bits T xs []) (old seed)).value.2 spec.records ∧
      (run seed (PaperPositionWordProgram.finish width bits T xs []) (old seed)).value.2.cursor=spec.cursor) ∧
    PaperAffineHash.mean (fun seed => units
      (run seed (PaperPositionWordProgram.finish width bits T xs []) (old seed)))≤
      1048576*(xs.length+1)*PaperAffineHash.samples width := by
  let client := PaperPositionWordProgram.finish width bits T xs []
  let spec := meaning client pc positions
  have trace := PaperPositionWordProgram.writes_meaning bits (T+1) xs [] pc positions position hr hw hx
    (by intro v hv;cases hv) ht
  have meaning : PaperPositionWordModel.Rep bits spec.records
        (PaperPositionOps.clearLoop (PaperPositionOps.writeLoop position (T+1) xs).cells []).cells ∧
      spec.calls=xs.length+([] : List Nat).length ∧ spec.words=16*xs.length+12*([] : List Nat).length+24 := by
    simpa only [spec,client,PaperPositionWordProgram.finish] using trace
  have calls : spec.calls=xs.length := by simpa only [List.length_nil,Nat.add_zero] using meaning.2.1
  have words : spec.words=16*xs.length+24 := by
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using meaning.2.2
  have executed := PaperRequestMean.correct_mean (by omega : 2≤width) client old pc positions hm hc
    (by rw [calls];exact room)
  have growth := PaperTreeWordState.client_growth client pc positions (hm (PaperAffineHash.sample width 0 0)).words
  refine ⟨by rw [calls] at growth;exact growth,?_,fun seed => ⟨(executed.1 seed).1,(executed.1 seed).2.2⟩,?_⟩
  · have source := congrArg Prod.fst (PaperPositionOps.write_loop_refines position (T+1) xs)
    change (PaperPositionOps.writeLoop position (T+1) xs).cells=(PositionStore.writeFrom position (T+1) xs).1 at source
    simpa only [PaperPositionOps.clearLoop,source] using meaning.1
  · exact Nat.le_trans executed.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width)
      (by rw [words,calls];omega))

structure State where
  replay : PaperFirstHitSuffixState.State
  links : OrderLinks.Store Nat
  rank : RankStore.Store Nat
  count : Nat

def prepare {width : Nat} (bits pivot T oldEnd : Nat) (xs : List Nat)
    (oldLinks : OrderLinks.Store Nat) (oldRank : RankStore.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperFirstHitSuffixState.State) : Result State :=
  let linked := links oldLinks pivot xs
  let ranked := PaperRankOps.replace oldRank T oldEnd xs
  let written := run seed (PaperPositionWordProgram.finish width bits T xs []) old.replay.position
  let counted := PaperRecordingRecord.count xs
  ⟨⟨⟨⟨old.replay.tree,written.value.2⟩,old.graph,old.graphNative⟩,
      linked.value,ranked.cells,T+counted.value⟩,
    units linked+ranked.words+units written+units counted+128,0⟩

theorem prepare_mean {width : Nat} (bits pivot T oldEnd capacity : Nat) (xs : List Nat)
    (oldLinks : OrderLinks.Store Nat) (oldRank : RankStore.Store Nat)
    (position : PositionStore.Store Nat) (graph : CircularIndex.State Nat Nat)
    (tree : CircularTree.State Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors)
    (positions graphRecords : List Entry) (pc gc : Cursor)
    (old : PaperAffineHash.Seed width → PaperFirstHitSuffixState.State)
    (hold : ∀ seed,PaperFirstHitSuffixState.Post bits seed records c pc positions graphRecords gc
      (old seed) graph tree (fun _ => false) (fun _ => false) bounds)
    (hr : PaperPositionWordModel.Rep bits positions position) (hw : 2*bits+2≤width)
    (hx : ∀ v,v∈xs → v<2^bits) (ht : T+1+xs.length≤2^width)
    (hfclear : PaperRankOps.Fits capacity (T+1) (oldEnd-T))
    (hfwrite : PaperRankOps.Fits capacity (T+1) xs.length)
    (room : positions.length+xs.length<2^(width-2)) :
    ∃ np npc,
      np.length≤positions.length+xs.length ∧
      PaperPositionWordModel.Rep bits np (PositionStore.writeFrom position (T+1) xs).1 ∧
      PaperRankOps.ReplaceRuns capacity oldRank T oldEnd xs (PaperRankOps.replace oldRank T oldEnd xs) ∧
      (∀ seed,PaperFirstHitSuffixState.Post bits seed records c npc np graphRecords gc
        (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)).value.replay
        graph tree (fun _ => false) (fun _ => false) bounds ∧
        (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)).value.links=(OrderLinks.replace oldLinks pivot xs).1 ∧
        (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)).value.rank=(RankStore.replace oldRank T oldEnd xs).1 ∧
        (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)).value.count=T+xs.length) ∧
      PaperAffineHash.mean (fun seed => units (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)))≤
        2097152*(oldEnd-T+xs.length+1)*PaperAffineHash.samples width := by
  let client := PaperPositionWordProgram.finish width bits T xs []
  let spec := meaning client pc positions
  have written := writes_mean bits T xs position positions pc (fun seed => (old seed).replay.position)
    (fun seed => (hold seed).replay.position) (fun seed => (hold seed).replay.position_control) hr hw hx ht room
  have linked := links_correct oldLinks pivot xs
  have ranked := PaperRankOps.replace_refines oldRank T oldEnd xs
  have rankWords := PaperRankOps.replace_words oldRank T oldEnd xs
  have count := PaperRecordingRecord.count_refines xs
  have countValue : (PaperRecordingRecord.count xs).value=xs.length :=
    count.1.trans (congrArg Prod.fst (GraphMeasure.count_correct_cost xs))
  refine ⟨spec.records,spec.cursor,written.1,written.2.1,
    PaperRankOps.replace_runs capacity oldRank T oldEnd xs hfclear hfwrite,?_,?_⟩
  · intro seed
    refine ⟨⟨⟨(hold seed).replay.tree,(written.2.2.1 seed).1,(written.2.2.1 seed).2⟩,
      (hold seed).graph,(hold seed).graph_control,(hold seed).graph_native⟩,linked.1,congrArg Prod.fst ranked,?_⟩
    change T+(PaperRecordingRecord.count xs).value=T+xs.length
    rw [countValue]
  · have he : (fun seed => units (prepare bits pivot T oldEnd xs oldLinks oldRank seed (old seed)))=
        (fun seed => units (run seed client (old seed).replay.position)+
          (units (links oldLinks pivot xs)+(PaperRankOps.replace oldRank T oldEnd xs).words+
            units (PaperRecordingRecord.count xs)+128)) := by
      funext seed;simp only [prepare,units,client];omega
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add written.2.2.2 (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) _,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    have countBound : units (PaperRecordingRecord.count xs)≤128*(xs.length+1) := by
      simp only [units] at count ⊢
      omega
    rw [rankWords]
    omega

theorem context_position (state : CircularCore.State Nat)
    (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    ctx.position=(PositionStore.writeFrom state.base.core.globalOrder.position (ctx.cutoff+1) ctx.suffix).1 := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  have rank := (PaperActiveCore.rank_refines state.base hs ins x y r succ pred).1
  change (PaperActiveCore.rank state.base hs ins x y r succ pred).value.2.core.globalOrder.position=
    (PositionStore.writeFrom state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position x).getD 0+1)
      (PaperActiveCore.rank state.base hs ins x y r succ pred).value.1).1
  rw [rank]
  exact DeferredRank.position state.base hs ins x y r succ pred

end DynamicLexBFS.PaperDeferredOrderMean
