module
public import PaperWholeSpaceTreePaid
public import PaperActiveJoinHead
public import PaperActiveJoinSource

public import PaperWholeSpaceGraphInventoryEdits

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 900000

/-! D4.2 / LEX:thm:correct and LEX:thm:complexity. Enumerate the concrete
active input and pass the actual banks into the paid graph and tree head. -/
namespace DynamicLexBFS.PaperWholeSpaceActiveCall
open Completion History CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceStoredStep

attribute [local irreducible] PaperActiveGatherMean.gather PaperActiveJoinHead.run

def beginCall {width : Nat} (bits : Nat) (ins : Bool) (r x y count registered : Nat)
    (links : OrderLinks.Store Nat) (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) :
    Result (List Nat × PaperActiveJoinHead.State) :=
  let gathered := PaperActiveGatherMean.gather bits x count (registered+1) links seed old.banks
  let headed := PaperActiveJoinHead.run bits ins r x y seed {old with banks := gathered.value.2}
  ⟨(gathered.value.1.2,headed.value),units gathered+units headed,0⟩

theorem begin_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before : List Nat) (old : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (oldGraph : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[x])
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (actual : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (frame : ∀ seed,PaperActiveJoinHead.Frame bits seed tr tc pr pc records cursors (actual seed) old.tree graph bounds)
    (position : PaperPositionWordModel.Rep bits pr old.base.core.globalOrder.position)
    (oldLive : List Nat) (stored : StoredRep bits records old.base.core.machine graph oldLive)
    (treeClosed : PaperTreeWordState.Closed bits old.tree (fun _ => false) (fun _ => false) bounds)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .incoming))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (old.tree.level x).getD 0+1<2^bits)
    (childRoom : old.tree.children.nextId+4<2^bits) (rootRoom : old.tree.roots.nextId+2<2^bits)
    (dictionaryRoom : Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr 32)
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let base := old.base.core
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let changed := (PaperHeadStored.run ins r base.globalOrder.position old.tree x y edited.incoming).value
    let call := fun seed => beginCall bits ins r x y base.globalOrder.count base.registered base.globalOrder.links seed (actual seed)
    ∃ th thc ph br bc,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits (br .outgoing) edited.outgoing ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits (br .incoming) edited.incoming ∧ PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr th 32 ∧ PaperTreeWordState.Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      br .certificate=records .certificate ∧ br .done=records .done ∧ (∀ bank,(br bank).length≤(records bank).length+6) ∧
      (∀ seed,(call seed).value.1=PaperActiveJoinSource.input old x ∧
        PaperActiveJoinHead.Frame bits seed th thc pr ph br bc (call seed).value.2 changed edited bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤2415919104*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (br .outgoing) ∧
      PaperWholeSpaceGraphInventory.OnlyRows bits V (br .incoming) := by
  let kept := pre++[x]
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let U := remaining V kept
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let base := old.base.core
  let h := History.run E 1 (pre++x::before) (Size.initial r V)
  have orderModel : OrderCore.Model E r V (pre++x::before) base := oldModel.core.core.core
  obtain ⟨cells,order,shape,model,replay,doneModel⟩ := orderModel.machine.2
  have entries := PaperActiveJoinSource.parameters ins E r x y V pre before old graph oldModel oldGraph hr hn hy target
    cells order shape model replay
  let input := PaperActiveJoinSource.input old x
  have inputEq : input=before++(fringe (interpret cells shape)).flatten := entries.1
  have inputLen : input.length=U.length := entries.2.1
  have nonempty : 1≤B := entries.2.2.2.2.2
  have Bparts : B=U.length+mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U+
      mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) U+1 := rfl
  have inputPlus : input.length+1≤B := by omega
  have inLength : (PaperGraphRead.row edited.incoming y).value.length+1≤B := entries.2.2.2.2.1
  have xIn : x∈V := (Completion.ready_prefix E r V (pre++x::before) hr hn (by simp) orderModel.rooted.2.2.2).subset (by simp)
  have fits : ∀ v∈V,v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  have larger : 7<2^bits := by have bound := Nat.pow_le_pow_right (by decide : 1≤2) hb; omega
  have enough := StoredEnumeration.recorded_fuel E r V (pre++x::before) (interpret cells shape) hr replay
  have gatherRoom : (records .certificate).length+16*((fringe (interpret cells shape)).flatten.length+1)<2^(width-2) := by
    have cap : (records .certificate).length+1048576*B<2^(width-2) := dictionaryRoom .certificate
    have len := congrArg List.length inputEq
    simp only [List.length_append] at len
    omega
  have gathered := PaperActiveGatherMean.correct_mean bits x (base.registered+1) pre before base.globalOrder
    base.machine h cells order shape orderModel.globalOrder orderModel.machine model replay
    (by rw [orderModel.registered]; exact enough) records cursors (fun seed => (actual seed).banks)
    (fun seed => (frame seed).banks) stored.word.certificate stored.word.closed hw larger gatherRoom
  let collect := fun seed => PaperActiveGatherMean.gather bits x base.globalOrder.count (base.registered+1)
    base.globalOrder.links seed (actual seed).banks
  let gc := put cursors .certificate
    (PaperRequestProgram.meaning (PaperLiveEnumeration.residue width bits (base.registered+1))
      (cursors .certificate) (records .certificate)).cursor
  let beforeHead := fun seed => {actual seed with banks := (collect seed).value.2}
  have gatheredFrame (seed) : PaperActiveJoinHead.Frame bits seed tr tc pr pc records gc
      (beforeHead seed) old.tree graph bounds :=
    ⟨(frame seed).tree,(frame seed).position,(frame seed).position_cursor,(gathered.1 seed).1,
      (frame seed).outgoing,(frame seed).incoming⟩
  have gatherReply (seed) : (collect seed).value.1.2=input := by
    rw [inputEq]
    exact congrArg Prod.snd (gathered.1 seed).2
  have gatherCost : PaperAffineHash.mean (fun seed => units (collect seed))≤268435456*(input.length+1)*
      PaperAffineHash.samples width := by rw [inputEq]; exact gathered.2
  change pr.length+64*B<2^(width-2) at positionRoom
  have headed := PaperActiveJoinHead.correct_mean_with_rows bits ins E r x y V pre before old graph bounds tr tc pr pc records gc
    beforeHead oldModel target oldGraph gatheredFrame position treeClosed stored.word.outgoing outClosed stored.word.incoming inClosed hw hb
    (fits r hr) (fits x xIn) (fits y hy) nextOut nextIn childRoom rootRoom headLevel treeRoom
    (by change pr.length+2*(PaperGraphRead.row edited.incoming y).value.length+4<2^(width-2); omega)
    (by have cap : (records .outgoing).length+1048576*B<_ := dictionaryRoom .outgoing; omega)
    (by have cap : (records .incoming).length+1048576*B<_ := dictionaryRoom .incoming; omega)
  obtain ⟨th,thc,ph,br,bc,editedModel,orep,oc,irep,ic,treeGrowth,headedClosed,certSame,doneSame,
    growth,headedFrame,headCost,rowOut,rowIn⟩ := headed
  let head := fun seed => PaperActiveJoinHead.run bits ins r x y seed (beforeHead seed)
  have out' : PaperWholeSpaceGraphInventory.OnlyRows bits V (br .outgoing) := by
    rw [rowOut]
    exact PaperWholeSpaceGraphInventory.edit_only bits V ins x y (records .outgoing) graph.outgoing
      (gc .outgoing) stored.word.outgoing (by omega) (fits x xIn) (fits y hy) xIn outKeys
  have in' : PaperWholeSpaceGraphInventory.OnlyRows bits V (br .incoming) := by
    rw [rowIn]
    exact PaperWholeSpaceGraphInventory.edit_only bits V ins y x (records .incoming) graph.incoming
      (gc .incoming) stored.word.incoming (by omega) (fits y hy) (fits x xIn) hy inKeys
  refine ⟨th,thc,ph,br,bc,editedModel,orep,oc,irep,ic,treeGrowth,headedClosed,certSame,doneSame,growth,?_,?_,out',in'⟩
  · intro seed
    exact ⟨gatherReply seed,headedFrame seed⟩
  · change PaperAffineHash.mean (fun seed => units (collect seed)+units (head seed)+0)≤_
    simp only [Nat.add_zero,PaperAffineHash.mean_add]
    have cost : PaperAffineHash.mean (fun seed => units (head seed))≤
        2147483648*((PaperGraphRead.row edited.incoming y).value.length+1)*PaperAffineHash.samples width := headCost
    refine Nat.le_trans (Nat.add_le_add gatherCost cost) ?_
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega

end DynamicLexBFS.PaperWholeSpaceActiveCall
