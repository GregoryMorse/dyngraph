module
public import PaperDeferredOrderEntry

@[expose] public section

/-! Compose actual deferred order/rank/position maintenance and the SAME
stored first-hit suffix/reset. The second phase consumes the dictionary
returned by the writes. The old graph/head bank family is a phase input;
full graph/head/certificate and later cleanup composition remains D2. -/
namespace DynamicLexBFS.PaperDeferredResumeMean
open PaperHashBuckets PaperLinearCursor PaperVerifierMeter PaperDeferredOrderMean
open PaperFirstHitSuffixSource PaperTreeCallGrowth

def resume {width : Nat} (bits r pivot T oldEnd : Nat) (xs : List Nat)
    (oldLinks : OrderLinks.Store Nat) (oldRank : RankStore.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperFirstHitSuffixState.State) : Result State :=
  let prepared := prepare bits pivot T oldEnd xs oldLinks oldRank seed old
  let finished := PaperSuffixMeanProgram.finish bits r T xs seed prepared.value.replay
  ⟨⟨finished.value,prepared.value.links,prepared.value.rank,prepared.value.count⟩,
    units prepared+units finished+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r pivot : Nat)
    (V kept : List Nat) (ctx : PaperActiveSuffixEntry.Context) (d : Nat → Nat) (reference : VirtualTree.State Nat)
    (established : PaperActiveSuffixEntry.Established E r V kept ctx d reference)
    (oldEnd : Nat) (oldLinks : OrderLinks.Store Nat) (oldRank : RankStore.Store Nat)
    (position : PositionStore.Store Nat)
    (hposition : ctx.position=(PositionStore.writeFrom position (ctx.cutoff+1) ctx.suffix).1)
    (hclear : PaperRankOps.Fits V.length (ctx.cutoff+1) (oldEnd-ctx.cutoff))
    (hwrite : PaperRankOps.Fits V.length (ctx.cutoff+1) ctx.suffix.length)
    (hr : r∈V) (hn : V.Nodup) (labels : ∀ v,v∈V → v<2^bits)
    (size : V.length<2^bits) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (bounds : Nat → Option Nat) (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors)
    (positions graphRecords : List Entry) (pc gc : Cursor)
    (old : PaperAffineHash.Seed width → PaperFirstHitSuffixState.State)
    (hold : ∀ seed,PaperFirstHitSuffixState.Post bits seed records c pc positions graphRecords gc
      (old seed) ctx.graph.outgoing ctx.tree (fun _ => false) (fun _ => false) bounds)
    (hrep : PaperPositionWordModel.Rep bits positions position)
    (htree : PaperTreeWordState.Closed bits ctx.tree (fun _ => false) (fun _ => false) bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords ctx.graph.outgoing)
    (hgraphClosed : PaperRowWordModel.Closed bits ctx.graph.outgoing)
    (hnextChild : ctx.tree.children.nextId+4*IndexedCost.mass (degree ctx.graph.outgoing) ctx.suffix<2^bits)
    (hnextRoot : ctx.tree.roots.nextId+2*IndexedCost.mass (degree ctx.graph.outgoing) ctx.suffix<2^bits)
    (hroom : Room width records (64*volume ctx.graph.outgoing ctx.suffix+4))
    (proom : positions.length+ctx.suffix.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := (PaperFirstHitFinish.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix ctx.tree).value
    ∃ np nr nc npc ngc,
      np.length≤positions.length+ctx.suffix.length ∧
      PaperPositionWordModel.Rep bits np ctx.position ∧
      Growth records nr (64*volume ctx.graph.outgoing ctx.suffix) ∧
      PaperTreeWordState.Closed bits changed.fields.tree changed.marked changed.fields.hit bounds ∧
      changed.marked=(fun _ => false) ∧ changed.fields.hit=(fun _ => false) ∧
      (∀ seed,PaperFirstHitSuffixState.Post bits seed nr nc npc np graphRecords ngc
        (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)).value.replay
        ctx.graph.outgoing changed.fields.tree changed.marked changed.fields.hit bounds ∧
        (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)).value.links=
          (OrderLinks.replace oldLinks pivot ctx.suffix).1 ∧
        (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)).value.rank=
          (RankStore.replace oldRank ctx.cutoff oldEnd ctx.suffix).1 ∧
        (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)).value.count=ctx.cutoff+ctx.suffix.length) ∧
      PaperAffineHash.mean (fun seed => units
        (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)))≤
        34359738368*(oldEnd-ctx.cutoff+(Completion.remaining V kept).length+
          IndexedCost.mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.outgoing v).length)
            (Completion.remaining V kept)+1)*PaperAffineHash.samples width := by
  have domains := PaperActiveSuffixEntry.word_domains E r V kept ctx d reference established bits width hr labels size (by omega)
  have wide : 2^bits≤2^width := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
  have fits : ctx.cutoff+1+ctx.suffix.length≤2^width := by
    dsimp only [PaperRankOps.Fits] at hwrite
    omega
  have prepared := prepare_mean bits pivot ctx.cutoff oldEnd V.length ctx.suffix oldLinks oldRank position
    ctx.graph.outgoing ctx.tree bounds records c positions graphRecords pc gc old hold hrep (by omega)
    domains.2.2.1 fits hclear hwrite (by omega)
  obtain ⟨np,npc,growthP,represented,rankRuns,postP,meanP⟩ := prepared
  have representedCtx : PaperPositionWordModel.Rep bits np ctx.position := by rw [hposition];exact represented
  let next := fun seed => (prepare bits pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)).value.replay
  have finished := PaperActiveSuffixEntry.phase_mean bits E r V kept ctx d reference established hr hn labels size hw hb
    bounds records c npc np graphRecords gc next (fun seed => (postP seed).1) representedCtx htree hgraph hgraphClosed
    hnextChild hnextRoot hroom (by omega) groom
  obtain ⟨nr,nc,npc2,ngc,growth,closed,marked,hit,post,meanS⟩ := finished
  refine ⟨np,nr,nc,npc2,ngc,growthP,representedCtx,growth,closed,marked,hit,?_,?_⟩
  · intro seed
    exact ⟨post seed,(postP seed).2.1,(postP seed).2.2.1,(postP seed).2.2.2⟩
  · have he : (fun seed => units (resume bits r pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed)))=
        (fun seed => units (prepare bits pivot ctx.cutoff oldEnd ctx.suffix oldLinks oldRank seed (old seed))+
          units (PaperSuffixMeanProgram.finish bits r ctx.cutoff ctx.suffix seed (next seed))+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add meanP meanS) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    have suffixBound := (List.nodup_append.mp established.ready.rooted.2.1).2.1.length_le_of_subset established.suffix_subset
    omega

end DynamicLexBFS.PaperDeferredResumeMean
