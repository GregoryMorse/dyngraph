module
public import PaperCleanupTailSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:thm:complexity, probability and aux. Actual residue replies
feed actual buckets, actual done replies select leaf-safe removals, and the
computed stream is then cleared from the returned position dictionary.
All logical source/invariant/size facts below are derived from OLD state. -/
namespace DynamicLexBFS.PaperCleanupTailMean
open History Completion IndexedCost PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperActiveJoinHead PaperTreeCallGrowth

def run {width : Nat} (bits r T oldCount registered : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperActiveJoinHead.State) : Result (List Nat × PaperActiveJoinHead.State) :=
  let residue := PaperRequestProgram.run seed (PaperLiveEnumeration.residue width bits (registered+1)) (old.banks .certificate)
  let buckets := PaperCleanupBucketsMean.build bits T (oldCount-T) residue.value.1 seed old.position
  let cleaned := PaperCleanupRunMean.run bits r buckets.value.1 seed ⟨old.tree,old.banks .done⟩
  let cleared := PaperRequestProgram.run seed (PaperPositionWordProgram.clears width bits buckets.value.1) buckets.value.2
  ⟨(buckets.value.1,{old with
      tree := cleaned.value.tree,
      position := cleared.value.2,
      banks := PaperBankProgram.put (PaperBankProgram.put old.banks .certificate residue.value.2) .done cleaned.value.done}),
    units residue+units buckets+units cleaned+units cleared+256,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (hcnew : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed)
      (PaperCleanupTailSource.before r (PaperActiveSuffixEntry.context state (CircularCore.supported E r V _ state hm) ins r x y graph))
      (PaperGraphIndex.edit ins graph x y).value bounds)
    (positionRep : PaperPositionWordModel.Rep bits pr
      (PaperActiveSuffixEntry.context state (CircularCore.supported E r V _ state hm) ins r x y graph).position)
    (wordPost : PaperStoredSearchRead.Post bits records
      (PaperCleanupTailSource.pending state (CircularCore.supported E r V _ state hm) ins r x y graph).core.machine
      (PaperGraphIndex.edit ins graph x y).value)
    (treeClosed : PaperTreeWordState.Closed bits
      (PaperCleanupTailSource.before r (PaperActiveSuffixEntry.context state (CircularCore.supported E r V _ state hm) ins r x y graph))
      (fun _ => false) (fun _ => false) bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v,v∈V → v<2^bits)
    (childRoom : (PaperCleanupTailSource.before r (PaperActiveSuffixEntry.context state (CircularCore.supported E r V _ state hm) ins r x y graph)).children.nextId+
      3*PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (rootRoom : (PaperCleanupTailSource.before r (PaperActiveSuffixEntry.context state (CircularCore.supported E r V _ state hm) ins r x y graph)).roots.nextId+
      PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (treeRoom : Room width tr (24*PaperActiveJoinSource.budget ins graph x y V pre+1))
    (bankRoom : PaperBankProgram.Room width records (128*PaperActiveJoinSource.budget ins graph x y V pre+32))
    (positionRoom : pr.length+2*PaperActiveJoinSource.budget ins graph x y V pre+1<2^(width-2)) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let p := PaperCleanupTailSource.pending state hs ins r x y graph
    let canonical := PaperCleanupTailSource.canonical state hs ins r x y graph
    let dead := PaperCleanupTailSource.stream state hs ins r x y graph
    let tree := (PaperBucketProgram.cleanup r p.core.machine.visited dead (PaperCleanupTailSource.before r ctx)).value
    let call := fun seed => run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (old seed)
    ∃ nr nc np npc bc,
      Growth tr nr (24*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      PaperPositionWordModel.Rep bits np canonical.core.globalOrder.position ∧
      (∃ reference,CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
        ∀ v,reference.present v=true ↔ v∈((pre++[x])++ctx.suffix)) ∧
      (∀ seed,Frame bits seed nr nc np npc records bc (call seed).value.2 tree ctx.graph bounds ∧
        (call seed).value.1=dead) ∧
      np.length≤pr.length+PaperActiveJoinSource.budget ins graph x y V pre ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        4294967296*PaperActiveJoinSource.budget ins graph x y V pre*PaperAffineHash.samples width := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let p := PaperCleanupTailSource.pending state hs ins r x y graph
  let canonical := PaperCleanupTailSource.canonical state hs ins r x y graph
  let dead := PaperCleanupTailSource.stream state hs ins r x y graph
  let before := PaperCleanupTailSource.before r ctx
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let raw := PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)
  let n := state.base.core.globalOrder.count-ctx.cutoff
  change before.children.nextId+3*B<2^bits at childRoom
  change before.roots.nextId+B<2^bits at rootRoom
  change Room width tr (24*B+1) at treeRoom
  change PaperBankProgram.Room width records (128*B+32) at bankRoom
  change pr.length+2*B+1<2^(width-2) at positionRoom
  obtain ⟨reference,related,invariant,visits,sorted,rootSelected,residueSubset,deadSubset,deadSize,rawBound,finalPosition,canonicalModel⟩ :=
    PaperCleanupTailSource.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha hcnew
  have remainingSize : (remaining V (pre++[x])).length+1≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  have deadLength : dead.length≤(remaining V (pre++[x])).length := deadSize
  have deadBound : dead.length+1≤B := by omega
  have rawSize : raw.2+raw.1.length+n+1≤32*B := rawBound
  have restore : DeferredRank.withPosition p canonical.core.globalOrder.position=canonical :=
    DeferredRank.restore state.base hs ins x y r (PaperFirstHitPass.neighbors ctx.graph.outgoing)
      (PaperFirstHitPass.neighbors ctx.graph.incoming)
  have rawSame : raw.1=(CleanupResidue.read canonical.core).1 := by
    have equality := congrArg (fun q : RankCore.State Nat => (CleanupResidue.read q.core).1) restore
    exact equality
  have finalRead := CleanupResidue.read_correct_cost (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix)
    canonical.core canonicalModel.core hr hn
  have remainingUnique : (remaining V ((pre++[x])++ctx.suffix)).Nodup := hn.filter _
  have remainingSubset : remaining V ((pre++[x])++ctx.suffix)⊆remaining V (pre++[x]) := by
    intro v hv
    have member := (mem_remaining V ((pre++[x])++ctx.suffix) v).mp hv
    exact (mem_remaining V (pre++[x]) v).mpr ⟨member.1,fun hk => member.2 (List.mem_append_left _ hk)⟩
  have rawLength : raw.1.length≤(remaining V (pre++[x])).length := by
    rw [rawSame,finalRead.1.length_eq]
    exact remainingUnique.length_le_of_subset remainingSubset
  have hsize : 1<2^bits := by have h:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega
  let reader := PaperLiveEnumeration.residue width bits (p.core.registered+1)
  let readSpec := PaperRequestProgram.meaning reader (cursors .certificate) (records .certificate)
  let residue := fun seed => PaperRequestProgram.run seed reader ((old seed).banks .certificate)
  have readView := PaperLiveEnumeration.residue_correct (width:=width) bits (p.core.registered+1) (records .certificate)
    p.core.machine.base.partition (cursors .certificate) wordPost.certificate.partition wordPost.closed.partition
    wordPost.closed.cells (by omega) hsize
  have readLaw := PaperRequestMean.correct_mean (by omega : 2≤width) reader (fun seed => (old seed).banks .certificate)
    (cursors .certificate) (records .certificate) (fun seed => ((hold seed).banks .certificate).1)
    (fun seed => ((hold seed).banks .certificate).2)
    (by have h:=bankRoom .certificate;have a : readSpec.calls≤raw.2 := readView.2.2.2
        change (records .certificate).length+readSpec.calls<_;omega)
  have residueReply : ∀ seed,(residue seed).value.1=raw.1 := fun seed => (readLaw.1 seed).2.1.trans readView.1
  have residueModels : ∀ seed,PaperLinearDictionary.Model seed (residue seed).value.2 (records .certificate) ∧
      (residue seed).value.2.cursor=readSpec.cursor := by
    intro seed
    refine ⟨?_,(readLaw.1 seed).2.2⟩
    have unchanged : readSpec.records=records .certificate := readView.2.1
    have observed : PaperLinearDictionary.Model seed (residue seed).value.2 readSpec.records := (readLaw.1 seed).1
    rw [unchanged] at observed;exact observed
  have residueMean : PaperAffineHash.mean (fun seed => units (residue seed))≤524288*(raw.2+1)*PaperAffineHash.samples width := by
    have scalar : readSpec.words+262144*(readSpec.calls+1)≤524288*(raw.2+1) := by
      have a : readSpec.words≤16384*(raw.2+1) := readView.2.2.1
      have b : readSpec.calls≤raw.2 := readView.2.2.2
      omega
    exact Nat.le_trans readLaw.2 (Nat.mul_le_mul_right _ scalar)
  let buckets := fun seed => PaperCleanupBucketsMean.build bits ctx.cutoff n raw.1 seed (old seed).position
  have bucketLaw := PaperCleanupBucketsMean.build_correct_mean bits ctx.cutoff n raw.1 ctx.position pr pc
    (fun seed => (old seed).position) (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    positionRep (by omega) (fun v hv => labels v (residueSubset hv))
    (by change pr.length+raw.1.length<_;omega)
  let bucketSpec := PaperRequestProgram.meaning (PaperCleanupBucketsMean.fill width bits ctx.cutoff raw.1
    (PaperOuterModel.rankClear (fun _ => none) 0 n).value) pc pr
  have bucketReply : ∀ seed,(buckets seed).value.1=dead := fun seed => (bucketLaw.1 seed).2.2
  let beforeClean := fun seed => (⟨(old seed).tree,(old seed).banks .done⟩ : PaperCleanupRunMean.State)
  have cleanModels : ∀ seed,PaperCleanupRunMean.Post bits seed tr tc (records .done) (cursors .done) (beforeClean seed) before bounds :=
    fun seed => ⟨(hold seed).tree,((hold seed).banks .done).1,((hold seed).banks .done).2⟩
  have cleanup := PaperCleanupRunMean.correct_mean bits r dead ((pre++[x])++ctx.suffix) (fun v => (pre++x::post).idxOf v)
    before reference p.core.machine.visited p.core.machine.done bounds tr tc (records .done) (cursors .done) beforeClean
    cleanModels wordPost.done wordPost.visited treeClosed related invariant rootSelected visits sorted hw hb (labels r hr)
    (fun v hv => labels v (deadSubset hv)) (by change before.children.nextId+3*dead.length<_;omega)
    (by change before.roots.nextId+dead.length<_;omega) (room_mono tr (by omega) treeRoom)
    (by have h:=bankRoom .done;omega)
  obtain ⟨nr,nc,ndc,growth,closedNext,relatedNext,invariantNext,cleanPost,cleanMean⟩ := cleanup
  let cleaned := fun seed => PaperCleanupRunMean.run bits r dead seed (beforeClean seed)
  let clearer := PaperPositionWordProgram.clears width bits dead
  let clearSpec := PaperRequestProgram.meaning clearer bucketSpec.cursor pr
  have clearView := PaperPositionWordProgram.clears_meaning (width:=width) bits dead bucketSpec.cursor pr ctx.position positionRep
    (by omega) (fun v hv => labels v (deadSubset hv))
  have clearCalls : clearSpec.calls=dead.length := clearView.2.1
  have clearWords : clearSpec.words=12*dead.length+24 := clearView.2.2
  have clearLaw := PaperRequestMean.correct_mean (by omega : 2≤width) clearer (fun seed => (buckets seed).value.2)
    bucketSpec.cursor pr (fun seed => (bucketLaw.1 seed).1) (fun seed => (bucketLaw.1 seed).2.1)
    (by change pr.length+clearSpec.calls<_;rw [clearCalls];omega)
  let cleared := fun seed => PaperRequestProgram.run seed clearer (buckets seed).value.2
  let np := clearSpec.records
  let npc := clearSpec.cursor
  let bc := PaperBankProgram.put (PaperBankProgram.put cursors .certificate readSpec.cursor) .done ndc
  have clearRep : PaperPositionWordModel.Rep bits np canonical.core.globalOrder.position := by
    have eq := congrArg Prod.fst (PaperPositionOps.clear_refines ctx.position dead)
    change (PaperPositionOps.clearLoop ctx.position dead).cells=(PositionStore.clear ctx.position dead).1 at eq
    rw [eq,finalPosition] at clearView
    exact clearView.1
  have clearGrowth : np.length≤pr.length+dead.length := by
    have g := PaperTreeWordState.client_growth clearer bucketSpec.cursor pr (hold (PaperAffineHash.sample width 0 0)).position.words
    change np.length≤pr.length+clearSpec.calls at g
    rw [clearCalls] at g;exact g
  have execution : ∀ seed,run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (old seed)=
      ⟨(dead,{old seed with
          tree := (cleaned seed).value.tree,
          position := (cleared seed).value.2,
          banks := PaperBankProgram.put (PaperBankProgram.put (old seed).banks .certificate (residue seed).value.2) .done (cleaned seed).value.done}),
        units (residue seed)+units (buckets seed)+units (cleaned seed)+units (cleared seed)+256,0⟩ := by
    intro seed
    let runtimeBuckets := PaperCleanupBucketsMean.build bits ctx.cutoff n (residue seed).value.1 seed (old seed).position
    let runtimeClean := PaperCleanupRunMean.run bits r runtimeBuckets.value.1 seed (beforeClean seed)
    let runtimeClear := PaperRequestProgram.run seed (PaperPositionWordProgram.clears width bits runtimeBuckets.value.1) runtimeBuckets.value.2
    have sameBuckets : runtimeBuckets=buckets seed := by
      dsimp only [runtimeBuckets];rw [residueReply seed]
    have sameClean : runtimeClean=cleaned seed := by
      dsimp only [runtimeClean];rw [sameBuckets,bucketReply seed]
    have sameClear : runtimeClear=cleared seed := by
      dsimp only [runtimeClear];rw [sameBuckets,bucketReply seed]
    have joined : (⟨(runtimeBuckets.value.1,{old seed with
          tree := runtimeClean.value.tree,
          position := runtimeClear.value.2,
          banks := PaperBankProgram.put (PaperBankProgram.put (old seed).banks .certificate (residue seed).value.2) .done runtimeClean.value.done}),
        units (residue seed)+units runtimeBuckets+units runtimeClean+units runtimeClear+256,0⟩ : Result (List Nat × PaperActiveJoinHead.State))=
        ⟨(dead,{old seed with
          tree := (cleaned seed).value.tree,
          position := (cleared seed).value.2,
          banks := PaperBankProgram.put (PaperBankProgram.put (old seed).banks .certificate (residue seed).value.2) .done (cleaned seed).value.done}),
        units (residue seed)+units (buckets seed)+units (cleaned seed)+units (cleared seed)+256,0⟩ := by
      rw [sameBuckets,sameClean,sameClear,bucketReply seed]
    simpa only [run,residue,reader,n,runtimeBuckets,runtimeClean,runtimeClear,beforeClean] using joined
  refine ⟨nr,nc,np,npc,bc,⟨by have h:=growth.children;omega,by have h:=growth.roots;omega,by have h:=growth.scalar;omega⟩,
    closedNext,clearRep,?_,?_,by omega,?_⟩
  · refine ⟨_,relatedNext,invariantNext.valid,?_⟩
    intro v;simpa only [List.not_mem_nil,or_false] using invariantNext.support v
  · intro seed
    change Frame bits seed nr nc np npc records bc
      (run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (old seed)).value.2
      (PaperBucketProgram.cleanup r p.core.machine.visited dead before).value ctx.graph bounds ∧
      (run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (old seed)).value.1=dead
    rw [execution seed]
    refine ⟨⟨(cleanPost seed).tree,(clearLaw.1 seed).1,(clearLaw.1 seed).2.2,?_,(hold seed).outgoing,(hold seed).incoming⟩,rfl⟩
    intro bank
    cases bank with
    | certificate => exact residueModels seed
    | done => exact ⟨(cleanPost seed).done,(cleanPost seed).cursor⟩
    | outgoing => exact (hold seed).banks .outgoing
    | incoming => exact (hold seed).banks .incoming
  · have clearMean : PaperAffineHash.mean (fun seed => units (cleared seed))≤524288*(dead.length+1)*PaperAffineHash.samples width := by
      have scalar : clearSpec.words+262144*(clearSpec.calls+1)≤524288*(dead.length+1) := by
        have a := clearWords
        have b := clearCalls
        omega
      exact Nat.le_trans clearLaw.2 (Nat.mul_le_mul_right _ scalar)
    have cost : (fun seed => units (run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (old seed)))=
        (fun seed => units (residue seed)+units (buckets seed)+units (cleaned seed)+units (cleared seed)+256) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add residueMean bucketLaw.2) cleanMean) clearMean) (Nat.le_refl _))
    rw [Nat.mul_comm (PaperAffineHash.samples width) 256,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end DynamicLexBFS.PaperCleanupTailMean
