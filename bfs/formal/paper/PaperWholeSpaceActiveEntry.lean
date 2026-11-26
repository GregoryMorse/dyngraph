module
public import PaperWholeSpaceActivePublish
public import PaperWholeSpaceEntryInvariant
public import PaperWholeSpaceHistoryPublish

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1600000

/-! D4.2 / LEX:thm:correct and LEX:thm:complexity. The complete active
branch returns a single logical next state for every retained seed, with
the invariant required by the following registered update. -/
namespace DynamicLexBFS.PaperWholeSpaceActivePublish
open Completion History ActualDistances PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperLinearCursor

def toEntry (registered : Nat) (out : Output) : PaperRawEntryProgram.State :=
  ⟨⟨⟨out.index.banks,out.fields.tree,out.index.position,out.outgoing,out.incoming⟩,out.fields.links,out.fields.rank,
    out.fields.count,out.index.nextNode,out.index.nextSlot⟩,out.fields.bounds,registered,out.index.tip⟩

attribute [local irreducible] PaperWholeSpaceActiveCall.run PaperWholeSpaceActiveFinish.run

theorem execute_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V pre before : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) (registeredSupport : PaperGraphSupport.Support E V)
    (records : Records) (cursors : Cursors) (pr : List Entry) (pc : Cursor)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V (pre++x::before) source records pr bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (tipFits : source.bfs.tip<2^bits)
    (nextOut : source.graph.outgoing.nextId+1<2^bits) (nextIn : source.graph.incoming.nextId+1<2^bits)
    (headLevel : (source.bfs.base.base.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins source.graph x y V pre<2^bits)
    (nodeRoom : source.bfs.base.base.base.core.machine.base.certificate.next+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+8))
    (childRoom : source.bfs.base.base.tree.children.nextId+8*PaperActiveJoinSource.budget ins source.graph x y V pre+16<2^bits)
    (rootRoom : source.bfs.base.base.tree.roots.nextId+4*PaperActiveJoinSource.budget ins source.graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins source.graph x y V pre<2^(width-2)) :
    let oldCore := source.bfs.base.base.base.core
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let E' := Dynamic.update ins E x y
    let B := PaperActiveJoinSource.budget ins source.graph x y V pre
    let call := fun seed => execute bits ins r x y (pre.length+1) oldCore.globalOrder.count oldCore.registered
      oldCore.machine.base.certificate.next oldCore.machine.base.nextSlot source.bfs.tip oldCore.globalOrder.links
      source.bfs.base.base.base.rank source.bfs.base.bounds seed (old seed).core.fields
    ∃ (after dead : List Nat) (next : PaperGrowingStored.State Nat) (nr : Records) (nc : Cursors)
      (np : List Entry) (npc : Cursor) (nt : PaperTreeWordState.Records) (ntc : PaperTreeWordState.Cursors),
      next.graph=edited ∧
      PaperWholeSpaceEntry.Invariant bits E' r V ((pre++[x])++after) next nr np bounds ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc
        (toEntry oldCore.registered (call seed).value) next bounds ∧ (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤562949953421312*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) ∧
      PaperTreeCallGrowth.Growth tr nt (256*B) ∧
      ∀ (reference : PaperGrowingStored.State Nat) (model : PaperGrowingStored.Model E r V (pre++x::before) reference),
        PaperWholeSpaceHistoryAlignment.Aligned source reference →
        let out := (PaperCachedStored.active ins E r x y V (pre++x::before) reference.graph reference.bfs model.2).value
        after=out.2.1 ∧ PaperWholeSpaceHistoryAlignment.Aligned next ⟨out.1,out.2.2.1⟩ := by
  let graph := source.graph
  let C := source.bfs.base.base
  let base := C.base.core
  let T := pre.length+1
  let kept := pre++[x]
  let E' := Dynamic.update ins E x y
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let U := remaining V kept
  let input := fun seed => (old seed).core.fields
  have oldModel : CircularCore.Model E r V (pre++x::before) C := inv.logical.2.1.core
  obtain ⟨oldLive,stored⟩ := inv.stored
  have edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v :=
    PaperInitialSearchFacts.neighbor_labels bits E graph V inv.logical.1 registeredSupport inv.labels
  have bodyLaw := PaperWholeSpaceActiveCall.run_with_agreement bits ins E r x y V pre before C graph oldModel inv.logical.1
    hr hn hy target edge closed bounds tr tc pr pc records cursors input (fun seed => (represented seed).fields)
    inv.position inv.positionKeys oldLive stored inv.inventory inv.scratch inv.doneKeys source.bfs.tip inv.logical.2.2 tipFits
    inv.tree inv.outgoing inv.incoming inv.outgoingKeys inv.incomingKeys hw hb size inv.labels edgeLabels nextOut nextIn headLevel
    timeRoom nodeRoom slotRoom childRoom rootRoom dictionaryRoom treeRoom positionRoom
  obtain ⟨after,dead,machine,tip,rr,rc,pi,pic,tt,ttc,tree,reference,d,rooted,logical,cache,rep,inventory,
    doneCount,scratch,keys,deadEq,pos,posRep,posKeys,posLen,graphModel,outClosed,inClosed,growth,closedTree,
    related,valid,present,shortest,fields,returned,bodyCost,outKeys,inKeys,certificateFrame,exactTree,searchAgrees⟩ := bodyLaw
  let body := fun seed => PaperWholeSpaceActiveCall.run bits ins r x y T base.globalOrder.count base.registered
    base.machine.base.certificate.next base.machine.base.nextSlot source.bfs.tip base.globalOrder.links seed (input seed)
  let call := fun seed => execute bits ins r x y T base.globalOrder.count base.registered
    base.machine.base.certificate.next base.machine.base.nextSlot source.bfs.tip base.globalOrder.links C.base.rank
    source.bfs.base.bounds seed (input seed)
  have len : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  have budget : U.length+1≤B := by
    dsimp only [B,U,kept,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope]
    omega
  have oldClosed := PaperActiveSuffixEntry.old_closed ins E x y V hy closed
  have oldRoot : RootedOrder E r V (kept++before) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using oldModel.core.core.core.rooted
  have suffixCount : after.length≤U.length := PaperCacheEvents.suffix_length E' r V kept after closed hr rooted
  have oldCount : before.length≤U.length := PaperCacheEvents.suffix_length E r V kept before oldClosed hr oldRoot
  have scalarRoom : tt.scalar.length+2*after.length<2^(width-2) := by
    have h : tr.scalar.length+512*B<2^(width-2) := treeRoom.scalar
    have g : tt.scalar.length≤tr.scalar.length+256*B := growth.scalar
    omega
  have labels : ∀ v∈V,v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (inv.labels v hv)
  obtain ⟨nextCursor,finished,spent⟩ := PaperWholeSpaceActiveFinish.run_returns bits ins E r x y V pre before after C
    source.bfs.base.bounds oldModel inv.logical.2.1.bounds hr hn target closed rooted tree d shortest fields tt ttc bounds
    (fun seed => (body seed).value.tree) (fun seed => (returned seed).1) hw hb labels scalarRoom
  let endTC : PaperTreeWordState.Cursors := {ttc with scalar := nextCursor}
  let tail := fun seed => PaperWholeSpaceActiveFinish.run bits r x kept.length base.globalOrder.count after
    base.globalOrder.links C.base.rank source.bfs.base.bounds seed (body seed).value.tree
  let positions := (PositionStore.replace base.globalOrder.position T before after).1
  let links := (OrderLinks.replace base.globalOrder.links x after).1
  let rank := (RankStore.replace C.base.rank kept.length base.globalOrder.count after).1
  let trim := PaperBoundaryProgram.trim source.bfs.base.bounds kept.length
  let boundary := (PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0) trim.value x (kept.length+1) after).value
  let selected := kept++after
  let levelState : PaperLexCore.State Nat := ⟨⟨⟨⟨machine,⟨links,positions,selected.length⟩,V.length⟩,rank⟩,tree⟩,boundary⟩
  let next : PaperGrowingStored.State Nat := ⟨edited,⟨levelState,tip⟩⟩
  have execution (seed) : call seed=⟨⟨(body seed).value.index,(tail seed).value,(body seed).value.outgoing,(body seed).value.incoming⟩,
      units (body seed)+units (tail seed)+128,0⟩ := by
    change publish bits r x T base.globalOrder.count base.globalOrder.links C.base.rank source.bfs.base.bounds seed (body seed)=_
    rw [←len]
    unfold publish
    rw [(returned seed).2.2.2.2.1]
  have pure (seed) : PaperTreeWordState.Post bits seed tt endTC (tail seed).value.tree tree
        (fun _ => false) (fun _ => false) bounds ∧
      OrderLinks.Model links selected ∧ RankStore.Model rank selected ∧
      BoundaryArray.Model boundary (BoundaryTrace.build r (fun v => (tree.level v).getD 0) selected) ∧
      (tail seed).value.count=selected.length ∧ (tail seed).value.links=links ∧ (tail seed).value.rank=rank ∧
      (tail seed).value.bounds=boundary := by
    obtain ⟨post,linked,ranked,bounded,count,l,r,b⟩ := finished seed
    have linksEq : (tail seed).value.links=links := l
    have rankEq : (tail seed).value.rank=rank := r
    have boundEq : (tail seed).value.bounds=boundary := b
    exact ⟨post,(by rw [←linksEq]; exact linked),(by rw [←rankEq]; exact ranked),
      (by rw [←boundEq]; exact bounded),count,linksEq,rankEq,boundEq⟩
  have semantic : PaperGrowingStored.Model E' r V selected next := by
    obtain ⟨_,l,k,b,_,_,_,_⟩ := pure (PaperAffineHash.sample width 0 0)
    exact ⟨graphModel,⟨⟨⟨⟨⟨⟨rooted,logical,⟨l,pos,rfl⟩,rfl⟩,k⟩,⟨d,shortest,fields⟩⟩,
      ⟨reference,valid,related⟩⟩,b⟩,cache⟩⟩
  have invariant : PaperWholeSpaceEntry.Invariant bits E' r V selected next rr pi bounds :=
    ⟨semantic,rep,inventory,scratch,keys,posRep,posKeys,posLen,closedTree,outClosed,inClosed,outKeys,inKeys,inv.labels⟩
  refine ⟨after,dead,next,rr,rc,pi,pic,tt,endTC,rfl,invariant,deadEq,?_,?_,certificateFrame,growth,?_⟩
  · intro seed
    change PaperRawEntryModel.Represented bits seed tt endTC pi pic rr rc
        (toEntry base.registered (call seed).value) next bounds ∧ (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead
    rw [execution seed]
    obtain ⟨treeFrame,_,_,_,count,linked,ranked,bounded⟩ := pure seed
    obtain ⟨_,bank,posDict,posCur,suffix,removed,nn,ns,readyTip,gOut,gIn⟩ := returned seed
    exact ⟨⟨⟨treeFrame,posDict,posCur,bank,gOut,gIn⟩,
      ⟨linked,ranked,count,nn,ns,bounded,oldModel.core.core.core.registered,readyTip⟩⟩,suffix,removed⟩
  · have sum : (fun seed => units (call seed)) = (fun seed => units (body seed)+units (tail seed)+128) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤562949953421312*B*PaperAffineHash.samples width
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 128]
    have a : PaperAffineHash.mean (fun seed => units (body seed))≤281474976710656*B*PaperAffineHash.samples width := bodyCost
    have b : PaperAffineHash.mean (fun seed => units (tail seed))≤2097152*(before.length+after.length+1)*PaperAffineHash.samples width := spent
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a b) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro reference model alignment
    let oldReference := reference.bfs.base.base
    let supported := CircularCore.supported E r V (pre++x::before) oldReference model.2.1.core
    have seen : IndexedReach.Seen machine.visited selected := by
      obtain ⟨_,_,_,_,visits,_,_⟩ := logical.1
      exact visits
    have compared := searchAgrees oldReference.base.core.machine supported alignment.search
    have published := PaperWholeSpaceHistoryAlignment.publish_agrees ins E r x y V pre before after dead
      source reference alignment inv.logical model hr hn hy target edge closed machine tip tree seen deadEq exactTree compared
    simpa only [next,levelState,selected,positions,links,rank,trim,boundary,kept,T,List.length_append,
      List.length_singleton] using published

theorem execute_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V pre before : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) (registeredSupport : PaperGraphSupport.Support E V)
    (records : Records) (cursors : Cursors) (pr : List Entry) (pc : Cursor)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V (pre++x::before) source records pr bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (tipFits : source.bfs.tip<2^bits)
    (nextOut : source.graph.outgoing.nextId+1<2^bits) (nextIn : source.graph.incoming.nextId+1<2^bits)
    (headLevel : (source.bfs.base.base.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins source.graph x y V pre<2^bits)
    (nodeRoom : source.bfs.base.base.base.core.machine.base.certificate.next+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+8))
    (childRoom : source.bfs.base.base.tree.children.nextId+8*PaperActiveJoinSource.budget ins source.graph x y V pre+16<2^bits)
    (rootRoom : source.bfs.base.base.tree.roots.nextId+4*PaperActiveJoinSource.budget ins source.graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins source.graph x y V pre<2^(width-2)) :
    let oldCore := source.bfs.base.base.base.core
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let E' := Dynamic.update ins E x y
    let B := PaperActiveJoinSource.budget ins source.graph x y V pre
    let call := fun seed => execute bits ins r x y (pre.length+1) oldCore.globalOrder.count oldCore.registered
      oldCore.machine.base.certificate.next oldCore.machine.base.nextSlot source.bfs.tip oldCore.globalOrder.links
      source.bfs.base.base.base.rank source.bfs.base.bounds seed (old seed).core.fields
    ∃ (after dead : List Nat) (next : PaperGrowingStored.State Nat) (nr : Records) (nc : Cursors)
      (np : List Entry) (npc : Cursor) (nt : PaperTreeWordState.Records) (ntc : PaperTreeWordState.Cursors),
      next.graph=edited ∧
      PaperWholeSpaceEntry.Invariant bits E' r V ((pre++[x])++after) next nr np bounds ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc
        (toEntry oldCore.registered (call seed).value) next bounds ∧ (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤562949953421312*B*PaperAffineHash.samples width ∧
       PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) := by
  obtain ⟨after,dead,next,nr,nc,np,npc,nt,ntc,graph,invariant,deadEq,returned,mean,certificate,_,_⟩ :=
    execute_with_agreement (width:=width) bits ins E r x y V pre before source hr hn hy target edge
      closed registeredSupport records cursors pr pc tr tc bounds old represented inv hw hb size tipFits
      nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom dictionaryRoom treeRoom positionRoom
  exact ⟨after,dead,next,nr,nc,np,npc,nt,ntc,graph,invariant,deadEq,returned,mean,certificate⟩

theorem execute_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V pre before : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) (registeredSupport : PaperGraphSupport.Support E V)
    (records : Records) (cursors : Cursors) (pr : List Entry) (pc : Cursor)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V (pre++x::before) source records pr bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (tipFits : source.bfs.tip<2^bits)
    (nextOut : source.graph.outgoing.nextId+1<2^bits) (nextIn : source.graph.incoming.nextId+1<2^bits)
    (headLevel : (source.bfs.base.base.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins source.graph x y V pre<2^bits)
    (nodeRoom : source.bfs.base.base.base.core.machine.base.certificate.next+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+
      2*PaperActiveJoinSource.budget ins source.graph x y V pre+8))
    (childRoom : source.bfs.base.base.tree.children.nextId+8*PaperActiveJoinSource.budget ins source.graph x y V pre+16<2^bits)
    (rootRoom : source.bfs.base.base.tree.roots.nextId+4*PaperActiveJoinSource.budget ins source.graph x y V pre+8<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins source.graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins source.graph x y V pre<2^(width-2)) :
    let oldCore := source.bfs.base.base.base.core
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let E' := Dynamic.update ins E x y
    let B := PaperActiveJoinSource.budget ins source.graph x y V pre
    let call := fun seed => execute bits ins r x y (pre.length+1) oldCore.globalOrder.count oldCore.registered
      oldCore.machine.base.certificate.next oldCore.machine.base.nextSlot source.bfs.tip oldCore.globalOrder.links
      source.bfs.base.base.base.rank source.bfs.base.bounds seed (old seed).core.fields
    ∃ (after dead : List Nat) (next : PaperGrowingStored.State Nat) (nr : Records) (nc : Cursors)
      (np : List Entry) (npc : Cursor) (nt : PaperTreeWordState.Records) (ntc : PaperTreeWordState.Cursors),
      next.graph=edited ∧
      PaperWholeSpaceEntry.Invariant bits E' r V ((pre++[x])++after) next nr np bounds ∧
      dead=before.reverse.filter (fun v => decide (v∉after)) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc
        (toEntry oldCore.registered (call seed).value) next bounds ∧ (call seed).value.index.suffix=after ∧ (call seed).value.index.dead=dead) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤562949953421312*B*PaperAffineHash.samples width := by
  obtain ⟨after,dead,next,nr,nc,np,npc,nt,ntc,graph,invariant,deadEq,returned,mean,_⟩ :=
    execute_with_certificate_frame (width:=width) bits ins E r x y V pre before source hr hn hy target edge
      closed registeredSupport records cursors pr pc tr tc bounds old represented inv hw hb size tipFits
      nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom dictionaryRoom treeRoom positionRoom
  exact ⟨after,dead,next,nr,nc,np,npc,nt,ntc,graph,invariant,deadEq,returned,mean⟩

end DynamicLexBFS.PaperWholeSpaceActivePublish
