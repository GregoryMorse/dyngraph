module
public import PaperActiveJoinSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: SAME primary active execution, from the paid old-position query
and enumeration through actual graph/head, correction/search and deferred
maintenance/suffix/reset. Later cleanup/boundary/cache remain separate.
Every table family and emitted suffix below is a conclusion of execution. -/
namespace DynamicLexBFS.PaperActiveJoinMean
open History Completion CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperActiveJoinHead

structure State where
  fields : PaperActiveJoinHead.State
  links : OrderLinks.Store Nat
  rank : RankStore.Store Nat
  count : Nat
  nextNode : Nat
  nextSlot : Nat

def replay (state : PaperActiveJoinHead.State) : PaperFirstHitSuffixState.State :=
  ⟨⟨state.tree,state.position⟩,state.banks .outgoing,state.outgoing⟩

def complete (old : PaperActiveJoinHead.State) (banks : PaperBankProgram.Stores)
    (out : PaperDeferredOrderMean.State) (next slot : Nat) : State :=
  ⟨⟨PaperBankProgram.put banks .outgoing out.replay.graph,out.replay.replay.tree,
      out.replay.replay.position,out.replay.graphNative,old.incoming⟩,
    out.links,out.rank,out.count,next,slot⟩

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y count registered next slot : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : Result (List Nat×State) :=
  let probe := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) old.position
  let T := probe.value.1.getD 0
  let gathered := PaperActiveGatherMean.gather bits x count (registered+1) links seed old.banks
  let headed := PaperActiveJoinHead.run bits ins r x y seed {old with banks := gathered.value.2,position := probe.value.2}
  let searched := PaperStoredResumeMean.execute bits T next slot r x y registered ins gathered.value.1.2
    headed.value.outgoing headed.value.incoming seed headed.value.banks
  let continued := PaperDeferredResumeMean.resume bits r x T count searched.value.1.1 links rank seed
    (replay {headed.value with banks := searched.value.2})
  ⟨(searched.value.1.1,complete headed.value searched.value.2 continued.value searched.value.1.2.1 searched.value.1.2.2),
    units probe+units gathered+units headed+units searched+units continued+512,0⟩

theorem joint_allowance (B input incoming core deferred : Nat) (positive : 1≤B)
    (hi : input+1≤B) (hp : incoming+1≤B) (hc : core≤3*B) (hd : deferred≤2*B) :
    524352+268435456*(input+1)+2147483648*(incoming+1)+35184372088832*core+
      34359738368*deferred+512≤281474976710656*B := by omega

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
    (childRoom : state.tree.children.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (rootRoom : state.tree.roots.nextId+2*PaperActiveJoinSource.budget ins graph x y V pre+4<2^bits)
    (dictionaryRoom : PaperBankProgram.Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (256*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let supported := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state supported ins r x y graph
    let source := PaperActiveJoinSource.search state supported ins r x y graph
    let changed := (PaperFirstHitFinish.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix ctx.tree).value
    let call := fun seed => execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
      state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot
      state.base.core.globalOrder.links state.base.rank seed (old seed)
    ∃ nr nc nt nd np npc,
      RootedOrder (Dynamic.update ins E x y) r V ((pre++[x])++source.suffix) ∧
      LeafMachine.Model source.state ((pre++[x])++source.suffix)
        (History.run (Dynamic.update ins E x y) 1 ((pre++[x])++source.suffix) (Size.initial r V)) ∧
      PaperStoredSearchRead.Post bits nr source.state ctx.graph ∧
      PaperPositionWordModel.Rep bits np ctx.position ∧
      PaperTreeWordState.Closed bits changed.fields.tree (fun _ => false) (fun _ => false) bounds ∧
      (∀ seed,Frame bits seed nt nd np npc nr nc (call seed).value.2.fields changed.fields.tree ctx.graph bounds ∧
        (call seed).value.1=source.suffix ∧
        (call seed).value.2.links=(OrderLinks.replace state.base.core.globalOrder.links x source.suffix).1 ∧
        (call seed).value.2.rank=(RankStore.replace state.base.rank ctx.cutoff state.base.core.globalOrder.count source.suffix).1 ∧
        (call seed).value.2.count=ctx.cutoff+source.suffix.length ∧
        (call seed).value.2.nextNode=source.state.base.certificate.next ∧
        (call seed).value.2.nextSlot=source.state.base.nextSlot) ∧
      (∀ bank,(nr bank).length≤(records bank).length+65536*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      np.length≤pr.length+PaperActiveJoinSource.budget ins graph x y V pre ∧
      PaperTreeCallGrowth.Growth tr nt (128*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        281474976710656*PaperActiveJoinSource.budget ins graph x y V pre*PaperAffineHash.samples width := by
  let supported := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state supported ins r x y graph
  let source := PaperActiveJoinSource.search state supported ins r x y graph
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let kept := pre++[x]
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  change pre.length+2+B<2^bits at timeRoom
  change state.base.core.machine.base.certificate.next+2*B+6<2^bits at nodeRoom
  change PaperMemberWordModel.Cell bits (state.base.core.machine.base.nextSlot+2*B+8) at slotRoom
  change state.tree.children.nextId+4*B+8<2^bits at childRoom
  change state.tree.roots.nextId+2*B+4<2^bits at rootRoom
  change PaperBankProgram.Room width records (1048576*B) at dictionaryRoom
  change PaperTreeCallGrowth.Room width tr (256*B) at treeRoom
  change pr.length+64*B<2^(width-2) at positionRoom
  have budgetFormula : B=(remaining V kept).length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) (remaining V kept)+
      mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) (remaining V kept)+1 := by rfl
  let input := PaperActiveJoinSource.input state x
  have orderModel : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  obtain ⟨cells,order,shape,baseModel,replayModel,doneModel⟩ := orderModel.machine.2
  have parameters := PaperActiveJoinSource.parameters ins E r x y V pre post state graph hm hg hr hn hy hkeep
    cells order shape baseModel replayModel
  have inputEq : input=post++(fringe (interpret cells shape)).flatten := parameters.1
  have inputSize : input.length=(remaining V kept).length := parameters.2.1
  have inputSubset : input⊆V := parameters.2.2.1
  have events : EventCharge.laterEvents (pre.length+1) (interpret cells shape)≤(remaining V kept).length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) (remaining V kept) := parameters.2.2.2.1
  have incomingSize : (PaperFirstHitPass.neighbors edited.incoming y).length+1≤B := parameters.2.2.2.2.1
  have positive : 1≤B := parameters.2.2.2.2.2
  have inputBudget : input.length+1≤B := by
    rw [inputSize,budgetFormula];omega
  let coreBudget := B+input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1
  have coreBound : coreBudget≤3*B := by
    dsimp only [coreBudget]
    rw [inputSize]
    omega
  have xMember : x∈V := (Completion.ready_prefix E r V (pre++x::post) hr hn (by simp) orderModel.rooted.2.2.2).subset (by simp)
  have plainLabels : ∀ v,v∈V → v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  have newLabels := PaperActiveJoinSource.edited_labels bits ins E graph x y hg edgeLabels (labels y hy)
  have hsize : 7<2^bits := by have p:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega
  have pivotPosition := GlobalOrder.pivot_position state.base.core.globalOrder pre post x orderModel.globalOrder
  have cutoff : ctx.cutoff=pre.length+1 := by
    change (state.base.core.globalOrder.position x).getD 0=pre.length+1
    rw [pivotPosition];rfl
  have sourceSuffix : ctx.suffix=source.suffix := PaperActiveJoinSource.suffix state supported ins r x y graph
  obtain ⟨d,reference,established,positionEq,clearFits,writeFits,oldCount,suffixCount,postBound,suffixBound⟩ :=
    PaperDeferredOrderEntry.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  change post.length≤(remaining V kept).length at postBound
  change ctx.suffix.length≤(remaining V kept).length at suffixBound
  have volume : PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix≤B := by
    have bound := established.volume_bound
    change PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix≤(remaining V kept).length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) (remaining V kept) at bound
    omega
  have suffixBudget : ctx.suffix.length≤B := by
    have v:=volume;dsimp only [PaperFirstHitSuffixSource.volume] at v;omega
  let getter := PaperPrefixScanWord.read width bits x
  let pc0 := PaperLinearPolicy.choose pc pr.length
  let getSpec := PaperRequestProgram.meaning getter pc pr
  let probed := fun seed => PaperRequestProgram.run seed getter (old seed).position
  have getMeaning := PaperPrefixScanWord.read_correct (width:=width) bits x pr state.base.core.globalOrder.position pc
    hposition (by omega) (plainLabels x xMember)
  change PaperRequestProgram.meaning getter pc pr=⟨state.base.core.globalOrder.position x,pr,pc0,64,1⟩ at getMeaning
  have getLaw := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).position) pc pr
    (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    (by rw [getMeaning];change pr.length+1<_;omega)
  have positionReply : ∀ seed,(probed seed).value.1.getD 0=ctx.cutoff := by
    intro seed
    have answer := (getLaw.1 seed).2.1
    rw [getMeaning] at answer
    exact congrArg (fun value => value.getD 0) answer
  have positionModels : ∀ seed,PaperLinearDictionary.Model seed (probed seed).value.2 pr ∧
      (probed seed).value.2.cursor=pc0 := by
    intro seed;have given := getLaw.1 seed;rw [getMeaning] at given;exact ⟨given.1,given.2.2⟩
  have fuel := StoredEnumeration.recorded_fuel E r V (pre++x::post) (interpret cells shape) hr replayModel
  have gatheredMean := PaperActiveGatherMean.correct_mean bits x (state.base.core.registered+1) pre post
    state.base.core.globalOrder state.base.core.machine (History.run E 1 (pre++x::post) (Size.initial r V)) cells order shape
    orderModel.globalOrder orderModel.machine baseModel replayModel (by rw [orderModel.registered];exact fuel)
    records cursors (fun seed => (old seed).banks) (fun seed => (hold seed).banks) hcertificate cc hw hsize
    (by have h:=dictionaryRoom .certificate;have l:=inputBudget;rw [inputEq,List.length_append] at l;omega)
  let gathered := fun seed => PaperActiveGatherMean.gather bits x state.base.core.globalOrder.count
    (state.base.core.registered+1) state.base.core.globalOrder.links seed (old seed).banks
  let gatherSpec := PaperRequestProgram.meaning (PaperLiveEnumeration.residue width bits (state.base.core.registered+1))
    (cursors .certificate) (records .certificate)
  let cg := PaperBankProgram.put cursors .certificate gatherSpec.cursor
  let beforeHead := fun seed => {old seed with banks := (gathered seed).value.2,position := (probed seed).value.2}
  have beforeFrame : ∀ seed,Frame bits seed tr tc pr pc0 records cg (beforeHead seed) state.tree graph bounds := by
    intro seed
    exact ⟨(hold seed).tree,(positionModels seed).1,(positionModels seed).2,
      (gatheredMean.1 seed).1,(hold seed).outgoing,(hold seed).incoming⟩
  have gatheredReply : ∀ seed,(gathered seed).value.1.2=input := by
    intro seed;have same := congrArg Prod.snd (gatheredMean.1 seed).2;rw [←inputEq] at same;exact same
  have headedMean := PaperActiveJoinHead.correct_mean bits ins E r x y V pre post state graph bounds tr tc pr pc0 records cg beforeHead
    hm hkeep hg beforeFrame hposition treeClosed outRep outClosed inRep inClosed hw hb (plainLabels r hr) (plainLabels x xMember) (plainLabels y hy)
    nextOut nextIn (by change state.tree.children.nextId+4<_;omega) (by change state.tree.roots.nextId+2<_;omega) headLevel
    (PaperTreeCallGrowth.room_mono tr (by omega) treeRoom)
    (by have h:=incomingSize;change pr.length+2*(PaperFirstHitPass.neighbors edited.incoming y).length+4<_;omega)
    (by have h:=dictionaryRoom .outgoing;omega) (by have h:=dictionaryRoom .incoming;omega)
  obtain ⟨hrc,hcc,hpc,br,bc,graphModel,orep,oclosed,irep,iclosed,headGrowth,headClosed,certRecords,doneRecords,headRecordGrowth,headModels,headMean⟩ := headedMean
  let headed := fun seed => PaperActiveJoinHead.run bits ins r x y seed (beforeHead seed)
  have coreModels : ∀ seed,PaperBankProgram.Models seed (headed seed).value.banks br bc := fun seed => (headModels seed).banks
  have certRep : PaperMachineWord.Rep bits (br .certificate) state.base.core.machine.base := by rw [certRecords];exact hcertificate
  have memoRep : PaperPositionWordModel.Rep bits (br .certificate) (fun _ => none) := by rw [certRecords];exact memo
  have doneRep : PaperPositionWordModel.Rep bits (br .done) state.base.core.machine.done := by rw [doneRecords];exact done
  have coreRoom : PaperBankProgram.Room width br (65536*coreBudget) := by
    intro bank
    have before := dictionaryRoom bank
    have growth := headRecordGrowth bank
    change (records bank).length+1048576*B<_ at before
    omega
  have searchSlot : PaperMemberWordModel.Cell bits (state.base.core.machine.base.nextSlot+input.length+B+4) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) slotRoom
  have coreMean := PaperStoredResumeMean.correct_mean (width:=width) bits ins E r x y V pre post input state.base.core.machine.base
    state.base.core.machine.done cells order shape state.base.core.globalOrder.position baseModel doneModel hr hn hy hkeep ha
    orderModel.rooted replayModel inputEq orderModel.globalOrder.2.1 edited graphModel closed br bc (fun seed => (headed seed).value.banks)
    coreModels certRep cc memoRep doneRep doneClosed orep irep oclosed iclosed hw hsize (plainLabels x xMember) newLabels
    (fun v hv => labels v (inputSubset hv)) (by rw [inputSize];exact Nat.lt_of_le_of_lt (List.length_filter_le _ V) size)
    timeRoom nodeRoom searchSlot coreRoom
  have sameSource : StoredExecutable.update state.base.core.machine.base state.base.core.machine.done (pre.length+1) supported input
      ins x y r state.base.core.globalOrder.position (PaperFirstHitPass.neighbors edited.outgoing)
      (PaperFirstHitPass.neighbors edited.incoming) V.length=source := by
    change StoredExecutable.update state.base.core.machine.base state.base.core.machine.done (pre.length+1) supported input
      ins x y r state.base.core.globalOrder.position (PaperFirstHitPass.neighbors edited.outgoing)
      (PaperFirstHitPass.neighbors edited.incoming) V.length=
        StoredExecutable.update state.base.core.machine.base state.base.core.machine.done ctx.cutoff supported input
          ins x y r state.base.core.globalOrder.position (PaperFirstHitPass.neighbors edited.outgoing)
          (PaperFirstHitPass.neighbors edited.incoming) state.base.core.registered
    rw [cutoff,orderModel.registered] <;> rfl
  dsimp only at coreMean
  rw [sameSource] at coreMean
  obtain ⟨nr,nc,rooted,terminal,leafModel,postCore,corePost,coreGrowth,meanCore⟩ := coreMean
  let searched := fun seed => PaperStoredResumeMean.execute bits ctx.cutoff state.base.core.machine.base.certificate.next
    state.base.core.machine.base.nextSlot r x y state.base.core.registered ins input
    (PaperRowWordModel.native edited.outgoing) (PaperRowWordModel.native edited.incoming) seed (headed seed).value.banks
  have searchPost : ∀ seed,PaperBankProgram.Models seed (searched seed).value.2 nr nc ∧
      (searched seed).value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot) := by
    intro seed
    change ctx.cutoff=pre.length+1 at cutoff
    simpa only [searched,source,PaperActiveJoinSource.search,cutoff,orderModel.registered] using corePost seed
  let beforeResume := fun seed => replay {(headed seed).value with banks := (searched seed).value.2}
  have resumeModels : ∀ seed,PaperFirstHitSuffixState.Post bits seed hrc hcc hpc pr (nr .outgoing) (nc .outgoing)
      (beforeResume seed) ctx.graph.outgoing ctx.tree (fun _ => false) (fun _ => false) bounds := by
    intro seed
    exact ⟨⟨(headModels seed).tree,(headModels seed).position,(headModels seed).position_cursor⟩,
      ((searchPost seed).1 .outgoing).1,((searchPost seed).1 .outgoing).2,(headModels seed).outgoing⟩
  have resRoom : PaperTreeCallGrowth.Room width hrc (64*PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix+4) :=
    PaperTreeCallGrowth.room_after tr hrc headGrowth (PaperTreeCallGrowth.room_mono tr (by omega) treeRoom)
  have headFront := PaperActiveJoinSource.head_frontier ins r x y state.base.core.globalOrder.position state.tree edited.incoming
  have childBound : ctx.tree.children.nextId≤state.tree.children.nextId+4 := headFront.1
  have rootBound : ctx.tree.roots.nextId≤state.tree.roots.nextId+2 := headFront.2
  have degreeVolume : mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix≤B := by
    have h:=volume;dsimp only [PaperFirstHitSuffixSource.volume] at h;omega
  have suffixChild : ctx.tree.children.nextId+4*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix<2^bits := by omega
  have suffixRoot : ctx.tree.roots.nextId+2*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix<2^bits := by omega
  have suffixPositionRoom : pr.length+ctx.suffix.length+1<2^(width-2) := by omega
  have suffixGraphRoom : (nr .outgoing).length+2<2^(width-2) := by
    have a : (nr .outgoing).length≤(br .outgoing).length+16384*coreBudget := coreGrowth .outgoing
    have b:=headRecordGrowth .outgoing
    have h:=dictionaryRoom .outgoing
    omega
  have resumeMean := PaperDeferredResumeMean.correct_mean bits (Dynamic.update ins E x y) r x V kept ctx d reference established
    state.base.core.globalOrder.count state.base.core.globalOrder.links state.base.rank state.base.core.globalOrder.position
    positionEq clearFits writeFits hr hn plainLabels size hw hb bounds hrc hcc pr (nr .outgoing) hpc (nc .outgoing) beforeResume resumeModels
    hposition headClosed postCore.outgoing oclosed
    suffixChild suffixRoot resRoom suffixPositionRoom suffixGraphRoom
  obtain ⟨np,ntr,ntc,npc,ngc,growthP,positionRep,treeGrowth,newClosed,marked,hit,postResume,meanResume⟩ := resumeMean
  let continued := fun seed => PaperDeferredResumeMean.resume bits r x ctx.cutoff state.base.core.globalOrder.count
    ctx.suffix state.base.core.globalOrder.links state.base.rank seed (beforeResume seed)
  let nbc := PaperBankProgram.put nc .outgoing ngc
  let changed := (PaperFirstHitFinish.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix ctx.tree).value
  have sourceModel := OrderUpdate.update_correct_cost ins E r x y V pre post state.base.core supported
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming) orderModel hr hn hy hkeep ha
    (PaperGraphRead.row_inputs edited _ graphModel).1 (PaperGraphRead.row_inputs edited _ graphModel).2.1
    (PaperGraphRead.row_inputs edited _ graphModel).2.2 closed
  have sourceLeaf : LeafMachine.Model source.state (kept++source.suffix)
      (History.run (Dynamic.update ins E x y) 1 (kept++source.suffix) (Size.initial r V)) := sourceModel.1.machine
  have execution : ∀ seed,execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank seed (old seed)=
      ⟨(source.suffix,complete (headed seed).value (searched seed).value.2 (continued seed).value
          source.state.base.certificate.next source.state.base.nextSlot),
        units (probed seed)+units (gathered seed)+units (headed seed)+units (searched seed)+units (continued seed)+512,0⟩ := by
    intro seed
    let runtimeSearch := PaperStoredResumeMean.execute bits ((probed seed).value.1.getD 0) state.base.core.machine.base.certificate.next
        state.base.core.machine.base.nextSlot r x y state.base.core.registered ins (gathered seed).value.1.2
        (headed seed).value.outgoing (headed seed).value.incoming seed (headed seed).value.banks
    let runtimeResume := PaperDeferredResumeMean.resume bits r x ((probed seed).value.1.getD 0) state.base.core.globalOrder.count
      runtimeSearch.value.1.1 state.base.core.globalOrder.links state.base.rank seed
      (replay {(headed seed).value with banks := runtimeSearch.value.2})
    have sameSearch : runtimeSearch=searched seed := by
      dsimp only [runtimeSearch]
      rw [positionReply seed,gatheredReply seed,(headModels seed).outgoing,(headModels seed).incoming] <;> rfl
    have sameResume : runtimeResume=continued seed := by
      dsimp only [runtimeResume]
      rw [sameSearch,positionReply seed,(searchPost seed).2,←sourceSuffix] <;> rfl
    have joined : (⟨(runtimeSearch.value.1.1,complete (headed seed).value runtimeSearch.value.2 runtimeResume.value
        runtimeSearch.value.1.2.1 runtimeSearch.value.1.2.2),
      units (probed seed)+units (gathered seed)+units (headed seed)+units runtimeSearch+units runtimeResume+512,0⟩ : Result (List Nat×State))=
      ⟨(source.suffix,complete (headed seed).value (searched seed).value.2 (continued seed).value
          source.state.base.certificate.next source.state.base.nextSlot),
        units (probed seed)+units (gathered seed)+units (headed seed)+units (searched seed)+units (continued seed)+512,0⟩ := by
      rw [sameSearch,sameResume,(searchPost seed).2] <;> rfl
    simpa only [execute,probed,getter,gathered,beforeHead,headed,runtimeSearch,runtimeResume] using joined
  have closedFinal : PaperTreeWordState.Closed bits changed.fields.tree (fun _ => false) (fun _ => false) bounds := by
    rw [marked,hit] at newClosed;exact newClosed
  -- Establish the returned-state interface before substituting the whole caller.
  -- This keeps state projections separate from the scalar expectation proof.
  have finalFrame : ∀ seed,Frame bits seed ntr ntc np npc nr nbc
      (complete (headed seed).value (searched seed).value.2 (continued seed).value
        source.state.base.certificate.next source.state.base.nextSlot).fields changed.fields.tree ctx.graph bounds := by
    intro seed
    have frame := (postResume seed).1
    rw [marked,hit] at frame
    refine ⟨frame.replay.tree,frame.replay.position,frame.replay.position_control,?_,frame.graph_native,(headModels seed).incoming⟩
    intro bank
    cases bank with
    | certificate => exact (searchPost seed).1 .certificate
    | done => exact (searchPost seed).1 .done
    | outgoing => exact ⟨frame.graph,frame.graph_control⟩
    | incoming => exact (searchPost seed).1 .incoming
  refine ⟨nr,nbc,ntr,ntc,np,npc,?_,sourceLeaf,postCore,positionRep,closedFinal,?_,?_,?_,?_,?_⟩
  · rw [←sourceSuffix];exact established.ready.rooted
  · intro seed
    simp only [execution seed]
    refine ⟨finalFrame seed,rfl,?_,?_,?_,rfl,rfl⟩
    · rw [←sourceSuffix];exact (postResume seed).2.1
    · rw [←sourceSuffix];exact (postResume seed).2.2.1
    · rw [←sourceSuffix];exact (postResume seed).2.2.2
  · intro bank
    have a:=coreGrowth bank
    have b:=headRecordGrowth bank
    change (nr bank).length≤(br bank).length+16384*coreBudget at a
    change (nr bank).length≤(records bank).length+65536*B
    omega
  · change np.length≤pr.length+B;omega
  · change PaperTreeCallGrowth.Growth tr ntr (128*B)
    exact ⟨by have a:=headGrowth.children;have b:=treeGrowth.children;omega,
      by have a:=headGrowth.roots;have b:=treeGrowth.roots;omega,
      by have a:=headGrowth.scalar;have b:=treeGrowth.scalar;omega⟩
  · let S := PaperAffineHash.samples width
    have probeCost : PaperAffineHash.mean (fun seed => units (probed seed))≤524352*S := by
      have probeWords : getSpec.words=64 := congrArg (fun view => view.words) getMeaning
      have probeCalls : getSpec.calls=1 := congrArg (fun view => view.calls) getMeaning
      have probeScalar : getSpec.words+262144*(getSpec.calls+1)=524352 := by omega
      calc
        _ ≤ (getSpec.words+262144*(getSpec.calls+1))*S := getLaw.2
        _ = 524352*S := congrArg (fun n => n*S) probeScalar
    have gatherCost : PaperAffineHash.mean (fun seed => units (gathered seed))≤268435456*(input.length+1)*S := by
      rw [inputEq];exact gatheredMean.2
    have headCost : PaperAffineHash.mean (fun seed => units (headed seed))≤
        2147483648*((PaperFirstHitPass.neighbors edited.incoming y).length+1)*S := headMean
    have coreCost : PaperAffineHash.mean (fun seed => units (searched seed))≤35184372088832*coreBudget*S := by
      simpa only [searched,cutoff,orderModel.registered,coreBudget,B,PaperActiveJoinSource.budget,S] using meanCore
    let deferredBudget := state.base.core.globalOrder.count-ctx.cutoff+(remaining V kept).length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) (remaining V kept)+1
    have deferredBound : deferredBudget≤2*B := by
      dsimp only [deferredBudget]
      rw [oldCount]
      omega
    have deferredCost : PaperAffineHash.mean (fun seed => units (continued seed))≤34359738368*deferredBudget*S := meanResume
    have cost : (fun seed => units (execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank seed (old seed)))=(fun seed => units (probed seed)+units (gathered seed)+units (headed seed)+
          units (searched seed)+units (continued seed)+512) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
      PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add probeCost gatherCost) headCost) coreCost) deferredCost
    rw [Nat.mul_comm (PaperAffineHash.samples width) 512]
    apply Nat.le_trans (Nat.add_le_add_right sum (512*S))
    have paid := Nat.mul_le_mul_right S (joint_allowance B input.length (PaperFirstHitPass.neighbors edited.incoming y).length
      coreBudget deferredBudget positive inputBudget incomingSize coreBound deferredBound)
    simpa only [Nat.add_mul] using paid

end DynamicLexBFS.PaperActiveJoinMean
