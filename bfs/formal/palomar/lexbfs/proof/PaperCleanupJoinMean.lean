module
public import PaperCleanupTailMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: the SAME primary active call feeds its actual returned banks, tree
and position memory into computed residue/bucket cleanup and stale-position
clearing. Only OLD mathematical and numeric inputs are premises. Boundary
and cache joins, global domains, histories and model space remain separate. -/
namespace DynamicLexBFS.PaperCleanupJoinMean
open History Completion CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperActiveJoinHead PaperTreeCallGrowth

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y count registered next slot : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) :
    Result (List Nat × List Nat × PaperActiveJoinMean.State) :=
  let probe := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) old.position
  let active := PaperActiveJoinMean.execute bits ins r x y count registered next slot links rank seed
    {old with position := probe.value.2}
  let tail := PaperCleanupTailMean.run bits r (probe.value.1.getD 0) count registered seed active.value.2.fields
  ⟨(active.value.1,tail.value.1,{active.value.2 with fields := tail.value.2}),
    units probe+units active+units tail+256,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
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
    (treeRoom : PaperTreeCallGrowth.Room width tr (256*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let source := PaperActiveJoinSource.search state hs ins r x y graph
    let p := PaperCleanupTailSource.pending state hs ins r x y graph
    let canonical := PaperCleanupTailSource.canonical state hs ins r x y graph
    let dead := PaperCleanupTailSource.stream state hs ins r x y graph
    let tree := (PaperBucketProgram.cleanup r p.core.machine.visited dead (PaperCleanupTailSource.before r ctx)).value
    let call := fun seed => execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
      state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
      state.base.rank seed (old seed)
    ∃ br bc nt nd np npc,
      RootedOrder (Dynamic.update ins E x y) r V ((pre++[x])++source.suffix) ∧
      LeafMachine.Model source.state ((pre++[x])++source.suffix)
        (History.run (Dynamic.update ins E x y) 1 ((pre++[x])++source.suffix) (Size.initial r V)) ∧
      PaperStoredSearchRead.Post bits br source.state ctx.graph ∧
      PaperPositionWordModel.Rep bits np canonical.core.globalOrder.position ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      (∃ reference,CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
        ∀ v,reference.present v=true ↔ v∈((pre++[x])++ctx.suffix)) ∧
      (∀ seed,Frame bits seed nt nd np npc br bc (call seed).value.2.2.fields tree ctx.graph bounds ∧
        (call seed).value.1=source.suffix ∧ (call seed).value.2.1=dead ∧
        (call seed).value.2.2.links=(OrderLinks.replace state.base.core.globalOrder.links x source.suffix).1 ∧
        (call seed).value.2.2.rank=(RankStore.replace state.base.rank ctx.cutoff state.base.core.globalOrder.count source.suffix).1 ∧
        (call seed).value.2.2.count=ctx.cutoff+source.suffix.length ∧
        (call seed).value.2.2.nextNode=source.state.base.certificate.next ∧ (call seed).value.2.2.nextSlot=source.state.base.nextSlot) ∧
      (∀ bank,(br bank).length≤(records bank).length+65536*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      np.length≤pr.length+2*PaperActiveJoinSource.budget ins graph x y V pre ∧
      Growth tr nt (256*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        1125899906842624*PaperActiveJoinSource.budget ins graph x y V pre*PaperAffineHash.samples width := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let source := PaperActiveJoinSource.search state hs ins r x y graph
  let p := PaperCleanupTailSource.pending state hs ins r x y graph
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  change state.tree.children.nextId+8*B+16<2^bits at childRoom
  change state.tree.roots.nextId+4*B+8<2^bits at rootRoom
  change PaperBankProgram.Room width records (1048576*B) at dictionaryRoom
  change Room width tr (256*B) at treeRoom
  change pr.length+64*B<2^(width-2) at positionRoom
  have positive : 1≤B := by dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  have original : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  have xMember : x∈V := (ready_prefix E r V (pre++x::post) hr hn (by simp) original.rooted.2.2.2).subset (by simp)
  have plain : ∀ v,v∈V → v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  let getter := PaperPrefixScanWord.read width bits x
  let spec := PaperRequestProgram.meaning getter pc pr
  let probed := fun seed => PaperRequestProgram.run seed getter (old seed).position
  have meaning := PaperPrefixScanWord.read_correct (width:=width) bits x pr state.base.core.globalOrder.position pc hposition (by omega) (plain x xMember)
  have query := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).position) pc pr
    (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    (by have calls : spec.calls=1 := congrArg (fun view => view.calls) meaning;change pr.length+spec.calls<_;omega)
  have beforeModels : ∀ seed,Frame bits seed tr tc pr spec.cursor records cursors
      {old seed with position := (probed seed).value.2} state.tree graph bounds := by
    intro seed
    have unchanged : spec.records=pr := congrArg (fun view => view.records) meaning
    have model : PaperLinearDictionary.Model seed (probed seed).value.2 spec.records := (query.1 seed).1
    rw [unchanged] at model
    exact ⟨(hold seed).tree,model,(query.1 seed).2.2,(hold seed).banks,(hold seed).outgoing,(hold seed).incoming⟩
  let before := fun seed => {old seed with position := (probed seed).value.2}
  let active := fun seed => PaperActiveJoinMean.execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
    state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
    state.base.rank seed (before seed)
  have primary := PaperActiveJoinMean.correct_mean bits ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
    bounds tr tc pr spec.cursor records cursors before beforeModels hposition hcertificate cc memo done doneClosed treeClosed
    outRep outClosed inRep inClosed hw hb size labels edgeLabels nextOut nextIn headLevel timeRoom nodeRoom slotRoom
    (by change state.tree.children.nextId+4*B+8<_;omega) (by change state.tree.roots.nextId+2*B+4<_;omega)
    dictionaryRoom treeRoom positionRoom
  obtain ⟨br,bc,r1,c1,p1,pc1,rooted,leafModel,postCore,position1,closed1,post1,bankGrowth,positionGrowth,treeGrowth,mean1⟩ := primary
  have initialGrowth : Growth tr r1 (128*B) := treeGrowth
  have position1Growth : p1.length≤pr.length+B := positionGrowth
  have bankBound : ∀ bank,(br bank).length≤(records bank).length+65536*B := bankGrowth
  obtain ⟨d,reference,established,positionEq,clearFits,writeFits,oldCount,suffixCount,postBound,suffixBound⟩ :=
    PaperDeferredOrderEntry.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  have formula : B=(remaining V (pre++[x])).length+
      mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.outgoing v).length) (remaining V (pre++[x]))+
      mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.incoming v).length) (remaining V (pre++[x]))+1 := rfl
  have volume : mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix≤B := by
    have h:=established.volume_bound
    change PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix≤(remaining V (pre++[x])).length+
      mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.outgoing v).length) (remaining V (pre++[x])) at h
    dsimp only [PaperFirstHitSuffixSource.volume] at h;omega
  have frontier := PaperCleanupTailSource.before_frontier r ctx
  have headFront := PaperActiveJoinSource.head_frontier ins r x y state.base.core.globalOrder.position state.tree ctx.graph.incoming
  have headChild : ctx.tree.children.nextId≤state.tree.children.nextId+4 := headFront.1
  have headRoot : ctx.tree.roots.nextId≤state.tree.roots.nextId+2 := headFront.2
  have newChild : (PaperCleanupTailSource.before r ctx).children.nextId+3*B<2^bits := by have h:=frontier.1;omega
  have newRoot : (PaperCleanupTailSource.before r ctx).roots.nextId+B<2^bits := by have h:=frontier.2;omega
  have newRoom : Room width r1 (24*B+1) := room_after tr r1 initialGrowth (room_mono tr (by omega) treeRoom)
  have newBanks : PaperBankProgram.Room width br (128*B+32) := by
    intro bank;have a:=dictionaryRoom bank;have b:=bankBound bank;omega
  have newPosition : p1.length+2*B+1<2^(width-2) := by omega
  have machinePost : PaperStoredSearchRead.Post bits br p.core.machine ctx.graph := by
    change PaperStoredSearchRead.Post bits br (PaperCleanupTailSource.pending state hs ins r x y graph).core.machine ctx.graph
    rw [PaperCleanupTailSource.machine_shape];exact postCore
  let afterPrimary := fun seed => (active seed).value.2.fields
  have tailLaw := PaperCleanupTailMean.correct_mean bits ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
    bounds r1 c1 p1 pc1 br bc afterPrimary (fun seed => (post1 seed).1) position1 machinePost closed1 hw hb plain
    newChild newRoot newRoom newBanks newPosition
  obtain ⟨nt,nd,np,npc,nbc,tailGrowth,closedFinal,positionFinal,validFinal,postTail,positionGrowthTail,meanTail⟩ := tailLaw
  have finalGrowth : Growth r1 nt (24*B) := tailGrowth
  have position2Growth : np.length≤p1.length+B := positionGrowthTail
  let tail := fun seed => PaperCleanupTailMean.run bits r ctx.cutoff state.base.core.globalOrder.count p.core.registered seed (afterPrimary seed)
  have registered : p.core.registered=state.base.core.registered := by rfl
  have cutoffReply : ∀ seed,(probed seed).value.1.getD 0=ctx.cutoff := by
    intro seed
    have answer := (query.1 seed).2.1.trans (congrArg (fun view => view.answer) meaning)
    exact congrArg (fun found => found.getD 0) answer
  let dead := PaperCleanupTailSource.stream state hs ins r x y graph
  have execution : ∀ seed,execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank seed (old seed)=
      ⟨(source.suffix,dead,{(active seed).value.2 with fields := (tail seed).value.2}),
        units (probed seed)+units (active seed)+units (tail seed)+256,0⟩ := by
    intro seed
    let rawTail := PaperCleanupTailMean.run bits r ((probed seed).value.1.getD 0) state.base.core.globalOrder.count
      state.base.core.registered seed (active seed).value.2.fields
    have same : rawTail=tail seed := by dsimp only [rawTail];rw [cutoffReply seed,←registered]
    have joined : (⟨((active seed).value.1,rawTail.value.1,{(active seed).value.2 with fields := rawTail.value.2}),
        units (probed seed)+units (active seed)+units rawTail+256,0⟩ : Result (List Nat × List Nat × PaperActiveJoinMean.State))=
        ⟨(source.suffix,dead,{(active seed).value.2 with fields := (tail seed).value.2}),
          units (probed seed)+units (active seed)+units (tail seed)+256,0⟩ := by
      rw [same,(post1 seed).2.1,(postTail seed).2]
    simpa only [execute,probed,getter,before,active,rawTail] using joined
  refine ⟨br,nbc,nt,nd,np,npc,rooted,leafModel,postCore,positionFinal,closedFinal,validFinal,?_,bankGrowth,?_,?_,?_⟩
  · intro seed
    simp only [execution seed]
    rcases (post1 seed).2 with ⟨suffixEq,linksEq,rankEq,countEq,nodeEq,slotEq⟩
    exact ⟨(postTail seed).1,rfl,rfl,linksEq,rankEq,countEq,nodeEq,slotEq⟩
  · change np.length≤pr.length+2*B;omega
  · change Growth tr nt (256*B)
    exact ⟨by have a:=initialGrowth.children;have b:=finalGrowth.children;omega,
      by have a:=initialGrowth.roots;have b:=finalGrowth.roots;omega,
      by have a:=initialGrowth.scalar;have b:=finalGrowth.scalar;omega⟩
  · have probeMean : PaperAffineHash.mean (fun seed => units (probed seed))≤524352*PaperAffineHash.samples width := by
      have a : spec.words=64 := congrArg (fun view => view.words) meaning
      have b : spec.calls=1 := congrArg (fun view => view.calls) meaning
      have scalar : spec.words+262144*(spec.calls+1)≤524352 := by omega
      exact Nat.le_trans query.2 (Nat.mul_le_mul_right _ scalar)
    have cost : (fun seed => units (execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank seed (old seed)))=(fun seed => units (probed seed)+units (active seed)+units (tail seed)+256) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add probeMean mean1) meanTail) (Nat.le_refl _))
    rw [Nat.mul_comm (PaperAffineHash.samples width) 256,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by change 524352+281474976710656*B+4294967296*B+256≤1125899906842624*B;omega)

end DynamicLexBFS.PaperCleanupJoinMean
