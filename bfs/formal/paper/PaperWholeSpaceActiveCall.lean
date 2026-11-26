module
public import PaperWholeSpaceActiveHead

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 900000

/-! D4.2 / LEX:thm:correct and LEX:thm:complexity.
The active branch enumerates its input, edits the graph and headed tree,
then connects the release-aware certificate and position pass to tree cleanup. -/
namespace DynamicLexBFS.PaperWholeSpaceActiveCall
open Completion History CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceBoundaryProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

attribute [local irreducible] beginCall resume_positioned PaperWholeSpaceTreeTail.execute

/-- The row handles are returned from the same graph edit and remain live
    with the returned dictionaries. The fixed caller charge includes this
    assembly of the result registers. -/
structure Output extends PaperWholeSpaceTreeTail.Output where
  outgoing : PaperRowWordModel.Native
  incoming : PaperRowWordModel.Native

def withRows (reply : Result PaperWholeSpaceTreeTail.Output) (outgoing incoming : PaperRowWordModel.Native) : Result Output :=
  ⟨⟨reply.value,outgoing,incoming⟩,reply.words,reply.requests⟩

def run {width : Nat} (bits : Nat) (ins : Bool)
    (r x y T count registered next slot tip : Nat) (links : OrderLinks.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) :
    Result Output :=
  let start := beginCall bits ins r x y count registered links seed old
  let h := start.value.2
  let indexed := resume_positioned bits T next slot r x y registered tip count ins start.value.1
    h.outgoing h.incoming seed h.banks h.position
  let first : Result PositionedReturn := ⟨indexed.value,units start+units indexed+128,0⟩
  withRows (PaperWholeSpaceTreeTail.execute bits r T h.outgoing seed first h.tree) h.outgoing h.incoming

theorem run_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before : List Nat) (old : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (oldGraph : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (actual : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (frame : ∀ seed,PaperActiveJoinHead.Frame bits seed tr tc pr pc records cursors (actual seed) old.tree graph bounds)
    (position : PaperPositionWordModel.Rep bits pr old.base.core.globalOrder.position) (positionKeys : OnlyDone bits pr)
    (oldLive : List Nat) (stored : StoredRep bits records old.base.core.machine graph oldLive)
    (occupied : CertificateInventory bits V records old.base.core.machine)
    (released : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (doneKeys : OnlyDone bits (records .done))
    (tip : Nat) (cache : PaperStoredRegistration.Cache old.base.core.machine tip) (tipFits : tip<2^bits)
    (treeClosed : PaperTreeWordState.Closed bits old.tree (fun _ => false) (fun _ => false) bounds)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .incoming))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (old.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (nodeRoom : old.base.core.machine.base.certificate.next+2*PaperActiveJoinSource.budget ins graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits
      (old.base.core.machine.base.nextSlot+2*PaperActiveJoinSource.budget ins graph x y V pre+8))
    (childRoom : old.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16<2^bits)
    (rootRoom : old.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[x]
    let E' := Dynamic.update ins E x y
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    let base := old.base.core
    let call := fun seed => run bits ins r x y T base.globalOrder.count base.registered
      base.machine.base.certificate.next base.machine.base.nextSlot tip base.globalOrder.links seed (actual seed)
    ∃ after dead final tip' rr rc pi pic tt ttc tree reference d,
      RootedOrder E' r V (kept++after) ∧
      LeafMachine.Model final (kept++after) (History.run E' 1 (kept++after) (Size.initial r V)) ∧
      PaperStoredRegistration.Cache final tip' ∧ (∃ live, StoredRep bits rr final edited live) ∧
      CertificateInventory bits V rr final ∧ (rr .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (rr .certificate) ∧ OnlyDone bits (rr .done) ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      PrefixVisited.Positions (PositionStore.replace base.globalOrder.position T before after).1 (kept++after) ∧
      PaperPositionWordModel.Rep bits pi (PositionStore.replace base.globalOrder.position T before after).1 ∧
      OnlyDone bits pi ∧ pi.length≤(kept++after).length ∧
      PaperGraphIndex.Model E' edited ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr tt (256*B) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
      (∀ v,reference.present v=true ↔ v∈kept++after) ∧
      ActualDistances.ShortestOn E' r (kept++after) d ∧
      AuxFields.Model (CircularTree.fields r tree) (kept++after) (ParentState.first E' r (kept++after)) d ∧
      (∀ seed, PaperTreeWordState.Post bits seed tt ttc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
        Models seed (call seed).value.index.banks rr rc ∧
        PaperLinearDictionary.Model seed (call seed).value.index.position pi ∧ (call seed).value.index.position.cursor=pic ∧
        (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead ∧
        (call seed).value.index.nextNode=final.base.certificate.next ∧
        (call seed).value.index.nextSlot=final.base.nextSlot ∧ (call seed).value.index.tip=tip' ∧
        (call seed).value.outgoing=PaperRowWordModel.native edited.outgoing ∧
        (call seed).value.incoming=PaperRowWordModel.native edited.incoming) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤281474976710656*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .outgoing) ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .incoming) ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (rr .certificate) ∧
      tree=(PaperBucketProgram.cleanup r final.visited dead (PaperCleanupTailSource.before r
        (PaperWholeSpaceTreeTail.context ins r x y kept before after old edited))).value ∧
      ∀ (referenceMachine : LeafMachine.State Nat) (supported : StoredExecutable.Supported referenceMachine.base),
        PaperWholeSpaceStoredFinish.Common base.machine referenceMachine →
        let fuel := V.length+3
        let ascent := PaperActiveCache.ascend referenceMachine.base.certificate.heap T fuel tip
        let oldRun := StoredExecutable.update referenceMachine.base referenceMachine.done T supported
          (PaperActiveJoinSource.input old x) ins x y r base.globalOrder.position
          (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming) V.length
        let descent := PaperActiveCache.descend oldRun.state.base.certificate.heap fuel ascent.value
        let normalized := PaperCacheNormalize.normalize oldRun.state descent.value
        after=oldRun.suffix ∧ tip'=normalized.tip ∧ PaperWholeSpaceStoredFinish.Common final normalized.state := by
  let T := pre.length+1
  let kept := pre++[x]
  let E' := Dynamic.update ins E x y
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let U := remaining V kept
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let base := old.base.core
  let m := base.machine.base
  let h := History.run E 1 (pre++x::before) (Size.initial r V)
  have orderModel : OrderCore.Model E r V (pre++x::before) base := oldModel.core.core.core
  obtain ⟨cells,order,shape,model,replay,doneModel⟩ := orderModel.machine.2
  have entries := PaperActiveJoinSource.parameters ins E r x y V pre before old graph oldModel oldGraph hr hn hy target
    cells order shape model replay
  let input := PaperActiveJoinSource.input old x
  have inputEq : input=before++(fringe (interpret cells shape)).flatten := entries.1
  have inputLen : input.length=U.length := entries.2.1
  have inputV : input⊆V := entries.2.2.1
  have nonempty : 1≤B := entries.2.2.2.2.2
  have Bparts : B=U.length+mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U+
      mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) U+1 := rfl
  let correction := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have correctionBound : correction≤2*B := by
    have e := entries.2.2.2.1
    change EventCharge.laterEvents T (interpret cells shape)≤U.length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U at e
    dsimp only [correction]
    omega
  have inputPlus : input.length+1≤B := by omega
  have inLength : (PaperGraphRead.row edited.incoming y).value.length+1≤B := entries.2.2.2.2.1
  have xIn : x∈V := (Completion.ready_prefix E r V (pre++x::before) hr hn (by simp) orderModel.rooted.2.2.2).subset (by simp)
  have fits : ∀ v∈V,v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  have larger : 7<2^bits := by have bound := Nat.pow_le_pow_right (by decide : 1≤2) hb; omega
  change old.tree.children.nextId+8*B+16<2^bits at childRoom
  change old.tree.roots.nextId+4*B+8<2^bits at rootRoom
  change pr.length+64*B<2^(width-2) at positionRoom
  let lead := fun seed => beginCall bits ins r x y base.globalOrder.count base.registered base.globalOrder.links seed (actual seed)
  let head := fun seed => (lead seed).value.2
  have begun := begin_returns bits ins E r x y V pre before old graph oldModel oldGraph hr hn hy target bounds
    tr tc pr pc records cursors actual frame position oldLive stored treeClosed outClosed inClosed outKeys inKeys hw hb labels
    nextOut nextIn headLevel (by omega) (by omega) dictionaryRoom
    (PaperTreeCallGrowth.room_mono tr (by omega : 32≤512*B) treeRoom) positionRoom
  obtain ⟨th,thc,ph,br,bc,editedModel,orep,oc,irep,ic,treeGrowth,headedClosed,certSame,doneSame,
    growth,headReply,leadMean,editedOut,editedIn⟩ := begun
  have banks (seed) : Models seed (head seed).banks br bc := (headReply seed).2.banks
  have coreRoom : Room width br (65536*(B+correction)) := by
    intro bank
    have cap : (records bank).length+1048576*B<2^(width-2) := dictionaryRoom bank
    have atHead := growth bank
    change (br bank).length+65536*(B+correction)<2^(width-2)
    omega
  change PaperMemberWordModel.Cell bits (m.nextSlot+2*B+8) at slotRoom
  have slot : PaperMemberWordModel.Cell bits (m.nextSlot+input.length+B+4) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) slotRoom
  have oldClosed := PaperActiveSuffixEntry.old_closed ins E x y V hy closed
  have count : base.globalOrder.count=(pre++x::before).length := orderModel.globalOrder.2.2
  have owns : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate) := by
    rw [←PartitionIdentity.rep_unique m.partition.outer 0 oldLive order stored.live model.partition.outer]
    exact stored.owned
  have cacheTip : PaperStoredRegistration.Tip shape tip := by
    obtain ⟨shape',tipModel,footprint,tipAt⟩ := cache
    rw [CertificateIdentity.valid_exact_unique m.certificate shape' shape tipModel model.certificate footprint] at tipAt
    exact tipAt
  have repaired := resume_positioned_with_agreement (width:=width) bits ins E r x y V pre before input m base.machine.done
    cells order shape base.globalOrder.position model doneModel hr hn hy target edge orderModel.rooted replay inputEq
    orderModel.globalOrder.2.1 edited editedModel closed br bc (fun seed => (head seed).banks) banks
    (by rw [certSame]; exact stored.word.certificate) stored.word.closed (by rw [certSame]; exact released.1)
    (by rw [certSame]; exact released.2) (by rw [certSame]; exact owns) (by rw [certSame]; exact stored.legal)
    (by rw [certSame]; exact occupied.1) (by rw [doneSame]; exact doneKeys) (by rw [doneSame]; exact stored.word.done) stored.word.done_closed
    orep irep oc ic hw larger (fits x xIn) (PaperActiveJoinSource.edited_labels bits ins E graph x y oldGraph edgeLabels (labels y hy))
    (fun v hv => labels v (inputV hv)) (by rw [inputLen]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ V) size)
    timeRoom nodeRoom slot coreRoom tip cacheTip tipFits oldClosed base.globalOrder.count count pr ph
    (fun seed => (head seed).position) (fun seed => (headReply seed).2.position) (fun seed => (headReply seed).2.position_cursor)
    position positionKeys fits (by change pr.length+2*U.length<2^(width-2); omega)
  obtain ⟨after,dead,final,tip',rr,rc,pi,pic,rooted,⟨history,replay',logical⟩,cached,⟨live,rep⟩,inventory,
    nd,scratch,supported,doneRoom,outRoom,rowFrame,ordered,stale,positions,piRep,piKeys,piLen,returned,repairCost,certificateFrame,searchAgrees⟩ := repaired
  let indexed := fun seed => resume_positioned bits T m.certificate.next m.nextSlot r x y V.length tip base.globalOrder.count
    ins input (PaperRowWordModel.native edited.outgoing) (PaperRowWordModel.native edited.incoming)
    seed (head seed).banks (head seed).position
  let first := fun seed => (⟨(indexed seed).value,units (lead seed)+units (indexed seed)+128,0⟩ : Result PositionedReturn)
  let selected := kept++after
  let ctx := PaperWholeSpaceTreeTail.context ins r x y kept before after old edited
  have canonicalReplay := LeafModel.transport final selected history (History.run E' 1 selected (Size.initial r V)) logical replay'
  have selectedV : selected⊆V := fun v hv => reachable_in E' r V closed hr v ((rooted.2.2.1 v).mpr hv)
  have selectedCount := List.Nodup.length_le_of_subset rooted.2.1 selectedV
  have piRoom : pi.length+1<2^(width-2) := by
    have larger := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits+1≤width-2)
    rw [Nat.pow_succ] at larger
    omega
  have available (seed) : Models seed (first seed).value.banks rr rc ∧
      PaperLinearDictionary.Model seed (first seed).value.position pi ∧ (first seed).value.position.cursor=pic ∧
      (first seed).value.suffix=after ∧ (first seed).value.dead=dead :=
    ⟨(returned seed).1,(returned seed).2.1,(returned seed).2.2.1,(returned seed).2.2.2.1,(returned seed).2.2.2.2.1⟩
  have oldSuffix : before.length≤U.length := by rw [←inputLen,inputEq,List.length_append]; omega
  have oldRoot : RootedOrder E r V (kept++before) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using orderModel.rooted
  have suffixLen : after.length≤U.length := PaperCacheEvents.suffix_length E' r V kept after closed hr rooted
  have initialCost : PaperAffineHash.mean (fun seed => units (first seed))≤
      (70368744177664*B)*PaperAffineHash.samples width := by
    change PaperAffineHash.mean (fun seed => units (lead seed)+units (indexed seed)+128+0)≤_
    simp only [Nat.add_zero]
    rw [PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 128]
    have coreCost : PaperAffineHash.mean (fun seed => units (indexed seed))≤
        (17592186044416*correction+4294967296*B+2097152*(before.length+3)+2097152*(after.length+3)+
          8388608*(U.length+1)+8389248)*PaperAffineHash.samples width := repairCost
    have leadCost : PaperAffineHash.mean (fun seed => units (lead seed))≤
        2415919104*B*PaperAffineHash.samples width := leadMean
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add leadCost coreCost) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  obtain ⟨_,_,_,established,_,_,_,_,_,_,_⟩ := PaperWholeSpaceTreeTail.establish ins E r x y V pre before after dead
    old edited final (History.run E' 1 selected (Size.initial r V)) oldModel editedModel hr hn target edge closed rooted canonicalReplay ordered
  have volume : PaperFirstHitSuffixSource.volume edited.outgoing after≤B := by
    have work := established.volume_bound
    change PaperFirstHitSuffixSource.volume edited.outgoing after≤U.length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U at work
    omega
  have degree : mass (PaperFirstHitSuffixSource.degree edited.outgoing) after≤B := by
    dsimp only [PaperFirstHitSuffixSource.volume] at volume
    omega
  have headFront := PaperActiveJoinSource.head_frontier ins r x y base.globalOrder.position old.tree edited.incoming
  have child : ctx.tree.children.nextId+4*mass (PaperFirstHitSuffixSource.degree edited.outgoing) after+3*U.length<2^bits := by
    have h : ctx.tree.children.nextId≤old.tree.children.nextId+4 := headFront.1
    omega
  have rootSlots : ctx.tree.roots.nextId+2*mass (PaperFirstHitSuffixSource.degree edited.outgoing) after+U.length<2^bits := by
    have h : ctx.tree.roots.nextId≤old.tree.roots.nextId+2 := headFront.2
    omega
  have remainingTree : PaperTreeCallGrowth.Room width th
      (64*PaperFirstHitSuffixSource.volume edited.outgoing after+24*U.length+4) :=
    PaperTreeCallGrowth.room_after tr th treeGrowth (PaperTreeCallGrowth.room_mono tr (by omega) treeRoom)
  have tail := PaperWholeSpaceTreeTail.execute_with_tree bits ins E r x y V pre before after dead old edited final
    (History.run E' 1 selected (Size.initial r V)) oldModel editedModel hr hn hy target edge closed rooted canonicalReplay ordered
    th thc bounds live rr rc pi pic first (fun seed => (head seed).tree) rep oc supported (70368744177664*B)
    initialCost hw hb size (fun v => fits v) piRoom outRoom doneRoom piRep available
    (fun seed => (headReply seed).2.tree) headedClosed child rootSlots remainingTree
  obtain ⟨tree,tt,ttc,fc,pic',d,reference,tailGrowth,closedTree,related,valid,present,shortest,fields,_,tailFrame,tailCost,exactTree⟩ := tail
  let call := fun seed => run bits ins r x y T base.globalOrder.count base.registered m.certificate.next m.nextSlot tip
    base.globalOrder.links seed (actual seed)
  have same (seed) : call seed=withRows
      (PaperWholeSpaceTreeTail.execute bits r ctx.cutoff (PaperRowWordModel.native edited.outgoing) seed (first seed) (head seed).tree)
      (PaperRowWordModel.native edited.outgoing) (PaperRowWordModel.native edited.incoming) := by
    have registered : base.registered=V.length := orderModel.registered
    have cutoff : ctx.cutoff=T := by simp only [ctx,PaperWholeSpaceTreeTail.context,kept,T,List.length_append,List.length_singleton]
    let h := head seed
    let repaired := resume_positioned bits T m.certificate.next m.nextSlot r x y base.registered tip base.globalOrder.count
      ins (lead seed).value.1 h.outgoing h.incoming seed h.banks h.position
    have repair : repaired=indexed seed := by
      dsimp only [repaired,h,indexed]
      rw [registered,(headReply seed).1,(headReply seed).2.outgoing,(headReply seed).2.incoming]
    change withRows (PaperWholeSpaceTreeTail.execute bits r T h.outgoing seed
      ⟨repaired.value,units (lead seed)+units repaired+128,0⟩ h.tree) h.outgoing h.incoming=_
    rw [repair,show h.outgoing=_ from (headReply seed).2.outgoing,show h.incoming=_ from (headReply seed).2.incoming,cutoff]
  have deadSize : dead.length≤U.length := by
    rw [ordered]
    exact Nat.le_trans (List.length_filter_le _ _) (by simpa only [List.length_reverse] using oldSuffix)
  have totalGrowth : PaperTreeCallGrowth.Growth tr tt (256*B) := by
    have combined := PaperTreeControllerSource.growth_add tr th tt treeGrowth tailGrowth
    obtain ⟨a,b,c⟩ := combined
    exact ⟨by omega,by omega,by omega⟩
  have len : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  refine ⟨after,dead,final,tip',rr,fc,pi,pic',tt,ttc,tree,reference,d,rooted,canonicalReplay,cached,⟨live,rep⟩,
    inventory,nd,scratch,supported,ordered,?_,?_,piKeys,piLen,editedModel,oc,ic,totalGrowth,closedTree,related,
    valid,present,shortest,fields,?_,?_,(by rw [rowFrame.1]; exact editedOut),(by rw [rowFrame.2]; exact editedIn),
    (by rw [←certSame]; exact certificateFrame),exactTree,
    fun reference supported same => searchAgrees reference supported ⟨same.fields,rfl,same.done,same.cells⟩⟩
  · change PrefixVisited.Positions (PositionStore.replace base.globalOrder.position T before after).1 selected
    rw [←len]; exact positions
  · change PaperPositionWordModel.Rep bits pi (PositionStore.replace base.globalOrder.position T before after).1
    rw [←len]; exact piRep
  · intro seed
    change PaperTreeWordState.Post bits seed tt ttc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
      Models seed (call seed).value.index.banks rr fc ∧
      PaperLinearDictionary.Model seed (call seed).value.index.position pi ∧ (call seed).value.index.position.cursor=pic' ∧
      (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead ∧
      (call seed).value.index.nextNode=final.base.certificate.next ∧
      (call seed).value.index.nextSlot=final.base.nextSlot ∧ (call seed).value.index.tip=tip' ∧
      (call seed).value.outgoing=PaperRowWordModel.native edited.outgoing ∧
      (call seed).value.incoming=PaperRowWordModel.native edited.incoming
    rw [same seed]
    obtain ⟨a,b,c,e,f,g,h,i,j⟩ := tailFrame seed
    obtain ⟨_,_,_,suffix,stream,next,slot,tip⟩ := returned seed
    exact ⟨a,b,c,e,f.trans suffix,g.trans stream,h.trans next,i.trans slot,j.trans tip,rfl,rfl⟩
  · change PaperAffineHash.mean (fun seed => units (call seed))≤_
    have eq : (fun seed => units (call seed))=(fun seed => units
        (PaperWholeSpaceTreeTail.execute bits r ctx.cutoff (PaperRowWordModel.native edited.outgoing) seed (first seed) (head seed).tree)) :=
      funext fun seed => congrArg units (same seed)
    rw [eq]
    refine Nat.le_trans tailCost (Nat.mul_le_mul_right _ ?_)
    change 70368744177664*B+18000000000*(U.length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U+1)≤281474976710656*B
    omega

theorem run_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before : List Nat) (old : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (oldGraph : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (actual : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (frame : ∀ seed,PaperActiveJoinHead.Frame bits seed tr tc pr pc records cursors (actual seed) old.tree graph bounds)
    (position : PaperPositionWordModel.Rep bits pr old.base.core.globalOrder.position) (positionKeys : OnlyDone bits pr)
    (oldLive : List Nat) (stored : StoredRep bits records old.base.core.machine graph oldLive)
    (occupied : CertificateInventory bits V records old.base.core.machine)
    (released : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (doneKeys : OnlyDone bits (records .done))
    (tip : Nat) (cache : PaperStoredRegistration.Cache old.base.core.machine tip) (tipFits : tip<2^bits)
    (treeClosed : PaperTreeWordState.Closed bits old.tree (fun _ => false) (fun _ => false) bounds)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .incoming))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (old.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (nodeRoom : old.base.core.machine.base.certificate.next+2*PaperActiveJoinSource.budget ins graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits
      (old.base.core.machine.base.nextSlot+2*PaperActiveJoinSource.budget ins graph x y V pre+8))
    (childRoom : old.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16<2^bits)
    (rootRoom : old.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[x]
    let E' := Dynamic.update ins E x y
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    let base := old.base.core
    let call := fun seed => run bits ins r x y T base.globalOrder.count base.registered
      base.machine.base.certificate.next base.machine.base.nextSlot tip base.globalOrder.links seed (actual seed)
    ∃ after dead final tip' rr rc pi pic tt ttc tree reference d,
      RootedOrder E' r V (kept++after) ∧
      LeafMachine.Model final (kept++after) (History.run E' 1 (kept++after) (Size.initial r V)) ∧
      PaperStoredRegistration.Cache final tip' ∧ (∃ live, StoredRep bits rr final edited live) ∧
      CertificateInventory bits V rr final ∧ (rr .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (rr .certificate) ∧ OnlyDone bits (rr .done) ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      PrefixVisited.Positions (PositionStore.replace base.globalOrder.position T before after).1 (kept++after) ∧
      PaperPositionWordModel.Rep bits pi (PositionStore.replace base.globalOrder.position T before after).1 ∧
      OnlyDone bits pi ∧ pi.length≤(kept++after).length ∧
      PaperGraphIndex.Model E' edited ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr tt (256*B) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
      (∀ v,reference.present v=true ↔ v∈kept++after) ∧
      ActualDistances.ShortestOn E' r (kept++after) d ∧
      AuxFields.Model (CircularTree.fields r tree) (kept++after) (ParentState.first E' r (kept++after)) d ∧
      (∀ seed, PaperTreeWordState.Post bits seed tt ttc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
        Models seed (call seed).value.index.banks rr rc ∧
        PaperLinearDictionary.Model seed (call seed).value.index.position pi ∧ (call seed).value.index.position.cursor=pic ∧
        (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead ∧
        (call seed).value.index.nextNode=final.base.certificate.next ∧
        (call seed).value.index.nextSlot=final.base.nextSlot ∧ (call seed).value.index.tip=tip' ∧
        (call seed).value.outgoing=PaperRowWordModel.native edited.outgoing ∧
        (call seed).value.incoming=PaperRowWordModel.native edited.incoming) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤281474976710656*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .outgoing) ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .incoming) ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (rr .certificate) := by
  obtain ⟨after,dead,final,tip',rr,rc,pi,pic,tt,ttc,tree,reference,d,rooted,replay,cache,representation,
    inventory,doneCount,scratch,doneKeys,deadEq,position',positionRep,positionKeys',positionLength,graphModel,
    closedOut,closedIn,growth,closedTree,related,valid,present,shortest,fields,returned,mean,keysOut,keysIn,certFrame,_,_⟩ :=
    run_with_agreement (width:=width) bits ins E r x y V pre before old graph oldModel oldGraph hr hn hy target
      edge closed bounds tr tc pr pc records cursors actual frame position positionKeys oldLive stored occupied
      released doneKeys tip cache tipFits treeClosed outClosed inClosed outKeys inKeys hw hb size labels edgeLabels
      nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom dictionaryRoom treeRoom positionRoom
  exact ⟨after,dead,final,tip',rr,rc,pi,pic,tt,ttc,tree,reference,d,rooted,replay,cache,representation,
    inventory,doneCount,scratch,doneKeys,deadEq,position',positionRep,positionKeys',positionLength,graphModel,
    closedOut,closedIn,growth,closedTree,related,valid,present,shortest,fields,returned,mean,keysOut,keysIn,certFrame⟩

theorem run_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before : List Nat) (old : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (oldGraph : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (actual : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (frame : ∀ seed,PaperActiveJoinHead.Frame bits seed tr tc pr pc records cursors (actual seed) old.tree graph bounds)
    (position : PaperPositionWordModel.Rep bits pr old.base.core.globalOrder.position) (positionKeys : OnlyDone bits pr)
    (oldLive : List Nat) (stored : StoredRep bits records old.base.core.machine graph oldLive)
    (occupied : CertificateInventory bits V records old.base.core.machine)
    (released : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (doneKeys : OnlyDone bits (records .done))
    (tip : Nat) (cache : PaperStoredRegistration.Cache old.base.core.machine tip) (tipFits : tip<2^bits)
    (treeClosed : PaperTreeWordState.Closed bits old.tree (fun _ => false) (fun _ => false) bounds)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .incoming))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (old.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (nodeRoom : old.base.core.machine.base.certificate.next+2*PaperActiveJoinSource.budget ins graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits
      (old.base.core.machine.base.nextSlot+2*PaperActiveJoinSource.budget ins graph x y V pre+8))
    (childRoom : old.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16<2^bits)
    (rootRoom : old.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[x]
    let E' := Dynamic.update ins E x y
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    let base := old.base.core
    let call := fun seed => run bits ins r x y T base.globalOrder.count base.registered
      base.machine.base.certificate.next base.machine.base.nextSlot tip base.globalOrder.links seed (actual seed)
    ∃ after dead final tip' rr rc pi pic tt ttc tree reference d,
      RootedOrder E' r V (kept++after) ∧
      LeafMachine.Model final (kept++after) (History.run E' 1 (kept++after) (Size.initial r V)) ∧
      PaperStoredRegistration.Cache final tip' ∧ (∃ live, StoredRep bits rr final edited live) ∧
      CertificateInventory bits V rr final ∧ (rr .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (rr .certificate) ∧ OnlyDone bits (rr .done) ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      PrefixVisited.Positions (PositionStore.replace base.globalOrder.position T before after).1 (kept++after) ∧
      PaperPositionWordModel.Rep bits pi (PositionStore.replace base.globalOrder.position T before after).1 ∧
      OnlyDone bits pi ∧ pi.length≤(kept++after).length ∧
      PaperGraphIndex.Model E' edited ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr tt (256*B) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
      (∀ v,reference.present v=true ↔ v∈kept++after) ∧
      ActualDistances.ShortestOn E' r (kept++after) d ∧
      AuxFields.Model (CircularTree.fields r tree) (kept++after) (ParentState.first E' r (kept++after)) d ∧
      (∀ seed, PaperTreeWordState.Post bits seed tt ttc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
        Models seed (call seed).value.index.banks rr rc ∧
        PaperLinearDictionary.Model seed (call seed).value.index.position pi ∧ (call seed).value.index.position.cursor=pic ∧
        (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead ∧
        (call seed).value.index.nextNode=final.base.certificate.next ∧
        (call seed).value.index.nextSlot=final.base.nextSlot ∧ (call seed).value.index.tip=tip' ∧
        (call seed).value.outgoing=PaperRowWordModel.native edited.outgoing ∧
        (call seed).value.incoming=PaperRowWordModel.native edited.incoming) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤281474976710656*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .outgoing) ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (rr .incoming) := by
  obtain ⟨after,dead,final,tip',rr,rc,pi,pic,tt,ttc,tree,reference,d,rooted,replay,cache,representation,
    inventory,doneCount,scratch,doneKeys,deadEq,position',positionRep,positionKeys',positionLength,graphModel,
    closedOut,closedIn,growth,closedTree,related,valid,present,shortest,fields,returned,mean,keysOut,keysIn,_⟩ :=
    run_with_certificate_frame (width:=width) bits ins E r x y V pre before old graph oldModel oldGraph hr hn hy target
      edge closed bounds tr tc pr pc records cursors actual frame position positionKeys oldLive stored occupied
      released doneKeys tip cache tipFits treeClosed outClosed inClosed outKeys inKeys hw hb size labels edgeLabels
      nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom dictionaryRoom treeRoom positionRoom
  exact ⟨after,dead,final,tip',rr,rc,pi,pic,tt,ttc,tree,reference,d,rooted,replay,cache,representation,
    inventory,doneCount,scratch,doneKeys,deadEq,position',positionRep,positionKeys',positionLength,graphModel,
    closedOut,closedIn,growth,closedTree,related,valid,present,shortest,fields,returned,mean,keysOut,keysIn⟩

end DynamicLexBFS.PaperWholeSpaceActiveCall
