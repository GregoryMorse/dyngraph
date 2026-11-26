module
public import PaperBoundaryJoinSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:thm:correct, LEX:lem:levels and LEX:thm:complexity.
Native endpoint truncation and the reply-driven boundary fill compose with
the actual primary/cleanup output. Only OLD invariants and numeric domains
are inputs. Cache work, initialized histories and global model space remain. -/
namespace DynamicLexBFS.PaperBoundaryJoinMean
open History Completion CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperActiveJoinHead PaperTreeCallGrowth

-- These phases are used through their proved result/reply interfaces.
-- Keeping them abstract avoids evaluating a traversal during field inference.
attribute [local irreducible] PaperCleanupJoinMean.execute PaperRequestProgram.run PaperActiveCore.rank PaperBoundaryProgram.run

structure Output where
  suffix : List Nat
  deleted : List Nat
  core : PaperActiveJoinMean.State
  boundaries : BoundaryArray.State

def replaceScalar (old : PaperActiveJoinMean.State) (scalar : PaperLinearDictionary.State) : PaperActiveJoinMean.State :=
  {old with fields := {old.fields with tree :=
    {old.fields.tree with tables := {old.fields.tree.tables with scalar := scalar}}}}

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y count registered next slot : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat) (boundaries : BoundaryArray.State)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : Result Output :=
  let probe := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) old.position
  let cut := PaperBoundaryProgram.trim boundaries (probe.value.1.getD 0)
  let active := PaperCleanupJoinMean.execute bits ins r x y count registered next slot links rank seed
    {old with position := probe.value.2}
  let fill := PaperRequestProgram.run seed
    (PaperBoundaryFillMean.program width bits r cut.value x (probe.value.1.getD 0+1) active.value.1)
    active.value.2.2.fields.tree.tables.scalar
  ⟨⟨active.value.1,active.value.2.1,replaceScalar active.value.2.2 fill.value.2,fill.value.1⟩,
    units probe+units cut+units active+units fill+256,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (boundaryModel : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (pre++x::post)))
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) state.tree graph bounds)
    (hposition : PaperPositionWordModel.Rep bits pr state.base.core.globalOrder.position)
    (hcertificate : PaperMachineWord.Rep bits (records .certificate) state.base.core.machine.base)
    (cc : PaperMachineWord.Closed bits state.base.core.machine.base)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.core.machine.done)
    (treeClosed : PaperTreeWordState.Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing) (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (state.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (nodeRoom : state.base.core.machine.base.certificate.next+2*PaperActiveJoinSource.budget ins graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.core.machine.base.nextSlot+2*PaperActiveJoinSource.budget ins graph x y V pre+8))
    (childRoom : state.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16<2^bits)
    (rootRoom : state.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (dictionaryRoom : PaperBankProgram.Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let source := PaperActiveJoinSource.search state hs ins r x y graph
    let canonical := PaperCleanupTailSource.canonical state hs ins r x y graph
    let dead := PaperCleanupTailSource.stream state hs ins r x y graph
    let next := PaperBoundaryJoinSource.body state hs ins r x y graph
    let cut := PaperBoundaryProgram.trim boundaries ctx.cutoff
    let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0)
      cut.value x (ctx.cutoff+1) ctx.suffix).value
    let call := fun seed => execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
      state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
      state.base.rank boundaries seed (old seed)
    ∃ br bc nt nd np npc,
      PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) ⟨next,filled⟩ ∧
      PaperStoredSearchRead.Post bits br source.state ctx.graph ∧
      PaperPositionWordModel.Rep bits np canonical.core.globalOrder.position ∧
      PaperTreeWordState.Closed bits next.tree (fun _ => false) (fun _ => false) bounds ∧
      (∀ seed,Frame bits seed nt nd np npc br bc (call seed).value.core.fields next.tree ctx.graph bounds ∧
        (call seed).value.suffix=ctx.suffix ∧ (call seed).value.deleted=dead ∧ (call seed).value.boundaries=filled ∧
        (call seed).value.core.links=(OrderLinks.replace state.base.core.globalOrder.links x ctx.suffix).1 ∧
        (call seed).value.core.rank=(RankStore.replace state.base.rank ctx.cutoff state.base.core.globalOrder.count ctx.suffix).1 ∧
        (call seed).value.core.count=ctx.cutoff+ctx.suffix.length ∧
        (call seed).value.core.nextNode=source.state.base.certificate.next ∧
        (call seed).value.core.nextSlot=source.state.base.nextSlot) ∧
      (∀ bank,(br bank).length≤(records bank).length+65536*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      np.length≤pr.length+2*PaperActiveJoinSource.budget ins graph x y V pre ∧
      Growth tr nt (256*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        4503599627370496*PaperActiveJoinSource.budget ins graph x y V pre*PaperAffineHash.samples width := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let source := PaperActiveJoinSource.search state hs ins r x y graph
  let next := PaperBoundaryJoinSource.body state hs ins r x y graph
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  change Room width tr (512*B) at treeRoom
  change pr.length+64*B<2^(width-2) at positionRoom
  have positive : 1≤B := by dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  have sourceFacts := PaperBoundaryJoinSource.derive ins E r x y V pre post state boundaries graph hm hg boundaryModel
    hr hn hy hkeep ha closed
  have plain : ∀ v,v∈V → v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  let getter := PaperPrefixScanWord.read width bits x
  let spec := PaperRequestProgram.meaning getter pc pr
  let probed := fun seed => PaperRequestProgram.run seed getter (old seed).position
  have meaning := PaperPrefixScanWord.read_correct (width:=width) bits x pr state.base.core.globalOrder.position pc
    hposition (by omega) (plain x sourceFacts.2.1)
  have query := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).position) pc pr
    (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    (by have calls : spec.calls=1 := congrArg (fun view => view.calls) meaning;change pr.length+spec.calls<_;omega)
  let before := fun seed => {old seed with position := (probed seed).value.2}
  have beforeModels : ∀ seed,Frame bits seed tr tc pr spec.cursor records cursors (before seed) state.tree graph bounds := by
    intro seed
    have unchanged : spec.records=pr := congrArg (fun view => view.records) meaning
    have model : PaperLinearDictionary.Model seed (probed seed).value.2 spec.records := (query.1 seed).1
    rw [unchanged] at model
    exact ⟨(hold seed).tree,model,(query.1 seed).2.2,(hold seed).banks,(hold seed).outgoing,(hold seed).incoming⟩
  let active := fun seed => PaperCleanupJoinMean.execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
    state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
    state.base.rank seed (before seed)
  have primary := PaperCleanupJoinMean.correct_mean bits ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
    bounds tr tc pr spec.cursor records cursors before beforeModels hposition hcertificate cc memo done doneClosed treeClosed
    outRep outClosed inRep inClosed hw hb size labels edgeLabels nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom
    dictionaryRoom (room_mono tr (by change 256*B≤512*B;omega) treeRoom) positionRoom
  obtain ⟨br,bc,nt,nd,np,npc,rooted,leafModel,wordPost,positionFinal,closedFinal,validFinal,postActive,bankGrowth,positionGrowth,treeGrowth,meanActive⟩ := primary
  have suffix : ctx.suffix=source.suffix := PaperActiveJoinSource.suffix state hs ins r x y graph
  have shape := PaperBoundaryJoinSource.body_shape state hs ins r x y graph
  have treeShape : next.tree=(PaperBucketProgram.cleanup r
      (PaperCleanupTailSource.pending state hs ins r x y graph).core.machine.visited
      (PaperCleanupTailSource.stream state hs ins r x y graph) (PaperCleanupTailSource.before r ctx)).value := shape.2
  have frame : ∀ seed,Frame bits seed nt nd np npc br bc (active seed).value.2.2.fields next.tree ctx.graph bounds := by
    intro seed
    have h := (postActive seed).1
    rw [←treeShape] at h
    exact h
  have finalClosed : PaperTreeWordState.Closed bits next.tree (fun _ => false) (fun _ => false) bounds := by
    rw [treeShape];exact closedFinal
  have activeReply : ∀ seed,(active seed).value.1=ctx.suffix := fun seed => (postActive seed).2.1.trans suffix.symm
  let cut := PaperBoundaryProgram.trim boundaries ctx.cutoff
  let client := PaperBoundaryFillMean.program width bits r cut.value x (ctx.cutoff+1) ctx.suffix
  let fillSpec := PaperRequestProgram.meaning client nd.scalar nt.scalar
  let filling := fun seed => PaperRequestProgram.run seed client (active seed).value.2.2.fields.tree.tables.scalar
  have fillRoom : nt.scalar.length+2*ctx.suffix.length<2^(width-2) := by
    have growth : nt.scalar.length≤tr.scalar.length+256*B := treeGrowth.scalar
    have room := treeRoom.scalar
    have length : ctx.suffix.length+1≤B := sourceFacts.2.2.2.1
    omega
  have fillLaw := PaperBoundaryFillMean.correct_mean bits r x (ctx.cutoff+1) ctx.suffix cut.value next.tree
    (fun _ => false) (fun _ => false) bounds nt.scalar nd.scalar
    (fun seed => (active seed).value.2.2.fields.tree.tables.scalar)
    (fun seed => (frame seed).tree.dictionaries.scalar) (fun seed => (frame seed).tree.control.scalar)
    (frame (PaperAffineHash.sample width 0 0)).tree.represented.scalar hw hb (plain x sourceFacts.2.1)
    (fun v hv => plain v (sourceFacts.2.2.1 hv)) fillRoom
  let nc : PaperTreeWordState.Cursors := ⟨nd.children,nd.roots,fillSpec.cursor⟩
  have finalFrame : ∀ seed,Frame bits seed nt nc np npc br bc
      (replaceScalar (active seed).value.2.2 (filling seed).value.2).fields next.tree ctx.graph bounds := by
    intro seed
    have oldFrame := frame seed
    refine ⟨⟨⟨oldFrame.tree.dictionaries.children,oldFrame.tree.dictionaries.roots,(fillLaw.2.1 seed).1⟩,
      ⟨oldFrame.tree.control.children,oldFrame.tree.control.roots,(fillLaw.2.1 seed).2.1⟩,
      oldFrame.tree.represented,oldFrame.tree.native⟩,oldFrame.position,oldFrame.position_cursor,
      oldFrame.banks,oldFrame.outgoing,oldFrame.incoming⟩
  have cutoffReply : ∀ seed,(probed seed).value.1.getD 0=ctx.cutoff := by
    intro seed
    have answer := (query.1 seed).2.1.trans (congrArg (fun view => view.answer) meaning)
    exact congrArg (fun found => found.getD 0) answer
  let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0) cut.value x (ctx.cutoff+1) ctx.suffix).value
  have execution : ∀ seed,execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank boundaries seed (old seed)=
      ⟨⟨ctx.suffix,(active seed).value.2.1,replaceScalar (active seed).value.2.2 (filling seed).value.2,filled⟩,
        units (probed seed)+units cut+units (active seed)+units (filling seed)+256,0⟩ := by
    intro seed
    let rawCut := PaperBoundaryProgram.trim boundaries ((probed seed).value.1.getD 0)
    let rawFill := PaperRequestProgram.run seed
      (PaperBoundaryFillMean.program width bits r rawCut.value x ((probed seed).value.1.getD 0+1) (active seed).value.1)
      (active seed).value.2.2.fields.tree.tables.scalar
    have sameCut : rawCut=cut := by dsimp only [rawCut];rw [cutoffReply seed]
    have sameFill : rawFill=filling seed := by dsimp only [rawFill];rw [sameCut,cutoffReply seed,activeReply seed]
    have joined : (⟨⟨(active seed).value.1,(active seed).value.2.1,replaceScalar (active seed).value.2.2 rawFill.value.2,rawFill.value.1⟩,
        units (probed seed)+units rawCut+units (active seed)+units rawFill+256,0⟩ : Result Output)=
        ⟨⟨ctx.suffix,(active seed).value.2.1,replaceScalar (active seed).value.2.2 (filling seed).value.2,filled⟩,
          units (probed seed)+units cut+units (active seed)+units (filling seed)+256,0⟩ := by
      rw [sameCut,sameFill,activeReply seed,(fillLaw.2.1 seed).2.2]
    simpa only [execute,probed,getter,before,active,rawCut,rawFill] using joined
  refine ⟨br,bc,nt,nc,np,npc,PaperBoundaryJoinSource.model ins E r x y V pre post state boundaries graph hm hg boundaryModel
    hr hn hy hkeep ha closed,wordPost,positionFinal,finalClosed,?_,bankGrowth,positionGrowth,treeGrowth,?_⟩
  · intro seed
    simp only [execution seed]
    rcases (postActive seed).2 with ⟨suffixEq,deletedEq,linksEq,rankEq,countEq,nodeEq,slotEq⟩
    refine ⟨finalFrame seed,rfl,deletedEq,rfl,?_,?_,?_,nodeEq,slotEq⟩
    · change (active seed).value.2.2.links=_;rw [suffix];exact linksEq
    · change (active seed).value.2.2.rank=_;rw [suffix];exact rankEq
    · change (active seed).value.2.2.count=_;rw [suffix];exact countEq
  · have probeMean : PaperAffineHash.mean (fun seed => units (probed seed))≤524352*PaperAffineHash.samples width := by
      have words : spec.words=64 := congrArg (fun view => view.words) meaning
      have calls : spec.calls=1 := congrArg (fun view => view.calls) meaning
      exact Nat.le_trans query.2 (Nat.mul_le_mul_right _ (by change spec.words+262144*(spec.calls+1)≤524352;omega))
    have cutWork : units cut≤65536*B := sourceFacts.2.2.2.2
    have cutMean : PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => units cut)≤65536*B*PaperAffineHash.samples width := by
      rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width)]
      exact Nat.mul_le_mul_right _ cutWork
    have fillMean : PaperAffineHash.mean (fun seed => units (filling seed))≤1048576*B*PaperAffineHash.samples width :=
      Nat.le_trans fillLaw.2.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sourceFacts.2.2.2.1))
    have cost : (fun seed => units (execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank boundaries seed (old seed)))=
        (fun seed => units (probed seed)+units cut+units (active seed)+units (filling seed)+256) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add probeMean cutMean) meanActive) fillMean) (Nat.le_refl _))
    rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 256,
      ←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by change 524352+65536*B+1125899906842624*B+1048576*B+256≤4503599627370496*B;omega)

end DynamicLexBFS.PaperBoundaryJoinMean
