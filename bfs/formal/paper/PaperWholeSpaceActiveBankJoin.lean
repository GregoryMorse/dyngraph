module
public import PaperWholeSpaceActiveBankPoints
public import PaperWholeSpacePositionedBankJoin
public import PaperWholeSpaceActiveCall

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. The dictionary observer follows the
actual active entry from gather through publication. The graph edit and
BFS auxiliary work carry the three certificate-owned banks. -/
namespace DynamicLexBFS.PaperWholeSpaceActiveCall
open Completion History CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceBoundaryProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory
open PaperWholeSpaceCorrectionPoints (Within within_append within_mono resident resident_peak)
open PaperWholeSpaceCacheMaintenance (certificateBanks model_certificate_banks)
open PaperCertificateSpaceModel (dictionaryWords)
open PaperTimeClausesModel (graphSize)

attribute [local irreducible] beginCall resume_positioned PaperWholeSpaceTreeTail.execute

theorem active_bank_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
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
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2))
    (oldSupport : PaperGraphSupport.Support E V) (support : PaperGraphSupport.Support (Dynamic.update ins E x y) V)
    (certKeys : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (certCount : (records .certificate).length≤27*graphSize E V+38)
    (doneCount : (records .done).length≤27*graphSize E V+38)
    (posCount : pr.length≤(pre++x::before).length) :
    let base := old.base.core
    ∀ seed, Within (350000*(graphSize (Dynamic.update ins E x y) V+1))
      (PaperWholeSpaceDispatch.activeBankPoints bits ins r x y (pre.length+1) base.globalOrder.count base.registered
        base.machine.base.certificate.next base.machine.base.nextSlot tip base.globalOrder.links seed (actual seed)) := by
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
  have oldUniverse : base.registered=V.length := orderModel.registered
  let G := graphSize E' V
  have oldSize : graphSize E V≤G+1 := PaperWholeSpaceGraphBounds.old_graph ins E x y V hn
  have editSize : V.length≤G := by change V.length≤V.length+Size.arcs E' V; omega
  have env := graph_envelope E' V kept edited editedModel support hn
  have budgetSize : B≤2*G+1 := by
    change B≤V.length+2*Size.arcs E' V+1 at env
    change B≤2*(V.length+Size.arcs E' V)+1
    omega
  have orderSize : (pre++x::before).length≤V.length := by
    apply orderModel.rooted.2.1.length_le_of_subset
    intro u member
    exact reachable_in E r V oldClosed hr u ((orderModel.rooted.2.2.1 u).mpr member)
  have positionsSize : pr.length≤V.length := Nat.le_trans posCount orderSize
  have certRoom : (records .certificate).length<2^(width-2) := by
    have room := dictionaryRoom .certificate
    omega
  have liveRoom : (records .done).length<2^(width-2) := by
    have room := dictionaryRoom .done
    omega
  have rawFringe : (fringe (interpret cells shape)).flatten.length≤V.length := by
    have len := congrArg List.length inputEq
    simp only [List.length_append] at len
    have available : U.length≤V.length := List.length_filter_le _ _
    omega
  have gathering := fun seed => PaperActiveGatherMean.gather_peak bits (base.registered+1)
    base.machine (pre++x::before) h cells order shape orderModel.machine model replay
    (by rw [oldUniverse]; exact enough) records cursors seed (actual seed).banks (frame seed).banks
    stored.word.certificate stored.word.closed hw larger (by omega) liveRoom
  let client := PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming)
  let reply := PaperRequestProgram.meaning client (gc .incoming) (records .incoming)
  let incoming := fun seed => PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins y x (actual seed).incoming)
    ((collect seed).value.2 .incoming)
  let headInput := fun seed => {PaperActiveJoinHead.head (actual seed) with incoming := (incoming seed).value.2}
  have editedRows := PaperRowWordMean.graph_edit_mean bits ins E graph x y (records .outgoing) (records .incoming)
    (gc .outgoing) (gc .incoming) (fun seed => (collect seed).value.2 .outgoing) (fun seed => (collect seed).value.2 .incoming)
    (fun seed => ((gatheredFrame seed).banks .outgoing).1) (fun seed => ((gatheredFrame seed).banks .outgoing).2)
    (fun seed => ((gatheredFrame seed).banks .incoming).1) (fun seed => ((gatheredFrame seed).banks .incoming).2)
    oldGraph stored.word.outgoing outClosed stored.word.incoming inClosed (by omega) (fits x xIn) (fits y hy)
    nextOut nextIn (by have h := dictionaryRoom .outgoing; omega) (by have h := dictionaryRoom .incoming; omega)
  have requests : reply.calls≤6 := editedRows.2.2.1.calls
  have baseIncomingRoom : (records .incoming).length+1048576*B<2^(width-2) := dictionaryRoom .incoming
  have clients := PaperRequestMean.correct_mean (by omega : 2≤width) client
    (fun seed => (collect seed).value.2 .incoming) (gc .incoming) (records .incoming)
    (fun seed => ((gatheredFrame seed).banks .incoming).1) (fun seed => ((gatheredFrame seed).banks .incoming).2)
    (by change (records .incoming).length+reply.calls<2^(width-2); omega)
  have incomingEq (seed) : incoming seed=PaperRequestProgram.run seed client ((collect seed).value.2 .incoming) := by
    unfold incoming client
    rw [(frame seed).incoming]
  have native (seed) : (incoming seed).value.1=PaperRowWordModel.native edited.incoming := by
    rw [incomingEq seed]
    exact (editedRows.2.2.2.1 seed).2.2.2
  obtain ⟨rows,rowsModel,_⟩ := editedModel.2
  have moved : reply.records.length≤(records .incoming).length+6 := by
    have step := PaperTreeWordState.client_growth client (gc .incoming) (records .incoming)
      ((gatheredFrame (PaperAffineHash.sample width 0 0)).banks .incoming).1.words
    change reply.records.length≤(records .incoming).length+reply.calls at step
    omega
  have heading := PaperHeadMean.position_points_peak bits ins r x y B edited.incoming rows rowsModel
    base.globalOrder.position pr reply.records reply.cursor headInput (fun seed => (frame seed).position)
    (fun seed => by change PaperLinearDictionary.Model seed (incoming seed).value.2 reply.records; rw [incomingEq seed]; exact (clients.1 seed).1)
    (fun seed => by change (incoming seed).value.2.cursor=reply.cursor; rw [incomingEq seed]; exact (clients.1 seed).2.2)
    position editedRows.2.2.1.represented editedRows.2.2.1.closed (by omega) (fits y hy)
    (by omega) (by omega) (by omega)
  have positioned := positioned_bank_peak (width:=width) bits ins E r x y V pre before input m base.machine.done
    cells order shape base.globalOrder.position model doneModel hr hn hy target edge orderModel.rooted replay inputEq
    orderModel.globalOrder.2.1 edited editedModel closed br bc (fun seed => (head seed).banks) banks
    (by rw [certSame]; exact stored.word.certificate) stored.word.closed (by rw [certSame]; exact released.1)
    (by rw [certSame]; exact released.2) (by rw [certSame]; exact owns) (by rw [certSame]; exact stored.legal)
    (by rw [certSame]; exact occupied.1) (by rw [doneSame]; exact doneKeys) (by rw [doneSame]; exact stored.word.done)
    stored.word.done_closed orep irep oc ic hw larger (fits x xIn)
    (PaperActiveJoinSource.edited_labels bits ins E graph x y oldGraph edgeLabels (labels y hy))
    (fun v hv => labels v (inputV hv)) (by rw [inputLen]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ V) size)
    timeRoom nodeRoom slot coreRoom tip cacheTip tipFits oldClosed base.globalOrder.count count pr ph
    (fun seed => (head seed).position) (fun seed => (headReply seed).2.position) (fun seed => (headReply seed).2.position_cursor)
    position positionKeys fits (by change pr.length+2*U.length<2^(width-2); omega) base orderModel rfl rfl oldSupport support
    editedOut editedIn (by rw [certSame]; exact certKeys) (by rw [certSame]; exact certCount)
    (by rw [doneSame]; exact doneCount) posCount size
  dsimp only
  intro seed
  have gatheredInput : (lead seed).value.1=input := (headReply seed).1
  have succEq : (head seed).outgoing=PaperRowWordModel.native edited.outgoing := (headReply seed).2.outgoing
  have predEq : (head seed).incoming=PaperRowWordModel.native edited.incoming := (headReply seed).2.incoming
  let p := resume_positioned bits T m.certificate.next m.nextSlot r x y V.length tip base.globalOrder.count ins input
    (PaperRowWordModel.native edited.outgoing) (PaperRowWordModel.native edited.incoming) seed (head seed).banks (head seed).position
  let resumed := resume_positioned bits T m.certificate.next m.nextSlot r x y base.registered tip base.globalOrder.count
    ins (lead seed).value.1 (head seed).outgoing (head seed).incoming seed (head seed).banks (head seed).position
  have sameResume : resumed=p := by
    dsimp only [resumed,p]
    rw [gatheredInput,succEq,predEq,oldUniverse]
  have positionFit := PaperLinearDictionary.room_bits seed (actual seed).position pr (frame seed).position (by omega) (by omega)
  have posWords := (PaperCertificateSpaceDictionary.bound seed (actual seed).position pr (frame seed).position (by omega)).1
  have held := resident_peak seed (certificateBanks (collect seed).value.2) (records .certificate) (records .done)
    (gc .certificate) (gc .done) (model_certificate_banks seed (collect seed).value.2 records gc (gatheredFrame seed).banks)
    (by omega) certRoom liveRoom
  have gatheredPeak := gathering seed
  have headPeak := heading seed
  let tail := PaperWholeSpaceTreeTail.execute bits r T (PaperRowWordModel.native edited.outgoing) seed p (head seed).tree
  have coreBudget := positioned seed
  let editPoints := PaperWholeSpaceBoundaryProgram.positionedPoints bits T m.certificate.next m.nextSlot r x y V.length
    tip base.globalOrder.count ins input (PaperRowWordModel.native edited.outgoing) (PaperRowWordModel.native edited.incoming)
    seed (head seed).banks (head seed).position
  let tailPoints := PaperWholeSpaceTreeTail.tailBankPoints bits r T (PaperRowWordModel.native edited.outgoing)
    seed p.value (head seed).tree
  let returned := resident (certificateBanks tail.value.index.banks)+dictionaryWords tail.value.index.position
  let gatherTrace := (PaperActiveGatherMean.gatherPoints bits (base.registered+1) seed (actual seed).banks).map
    (dictionaryWords (actual seed).position + ·)
  let headTrace := (PaperHeadMean.positionPoints bits ins r x y (incoming seed).value.1 seed (headInput seed)).map
    (resident (certificateBanks (collect seed).value.2) + ·)
  let replayTrace := positionedPoints bits T m.certificate.next m.nextSlot r x y base.registered tip base.globalOrder.count
    ins (lead seed).value.1 (head seed).outgoing (head seed).incoming seed (head seed).banks (head seed).position
  have sameReplay : replayTrace=editPoints := by
    dsimp only [replayTrace,editPoints]
    rw [gatheredInput,succEq,predEq,oldUniverse]
  let tailTrace := PaperWholeSpaceTreeTail.tailBankPoints bits r T (head seed).outgoing
    seed resumed.value (head seed).tree
  have sameTail : tailTrace=tailPoints := by
    dsimp only [tailTrace,tailPoints]
    rw [succEq,sameResume]
  let output := PaperWholeSpaceTreeTail.execute bits r T (head seed).outgoing seed resumed (head seed).tree
  have outputEq : output=tail := by
    dsimp only [output,tail]
    rw [succEq,sameResume]
  change Within (350000*(G+1)) (gatherTrace ++ headTrace ++ replayTrace ++ tailTrace ++
    [resident (certificateBanks output.value.index.banks)+dictionaryWords output.value.index.position])
  rw [sameReplay,sameTail,outputEq]
  change Within (350000*(G+1)) (gatherTrace ++ headTrace ++ editPoints ++ tailPoints ++ [returned])
  simp only [List.append_assoc]
  apply within_append
  · intro point member
    obtain ⟨used,seen,rfl⟩ := List.mem_map.mp member
    have count := gatheredPeak used seen
    omega
  · apply within_append
    · intro point member
      obtain ⟨used,seen,rfl⟩ := List.mem_map.mp member
      rw [native seed] at seen
      have count := headPeak used seen
      omega
    · apply within_append coreBudget.1
      have tailPeak := coreBudget.2 (head seed).tree
      apply within_append (within_mono tailPeak (by omega))
      intro point member
      rw [List.mem_singleton.mp member]
      have visible := PaperWholeSpaceTreeTail.tail_return_point bits r T (PaperRowWordModel.native edited.outgoing)
        seed p (head seed).tree
      exact Nat.le_trans (tailPeak returned visible) (by omega)

end DynamicLexBFS.PaperWholeSpaceActiveCall
