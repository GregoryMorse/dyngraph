module
public import PaperActiveGatherMean
public import PaperHeadMean
public import PaperDeferredResumeMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Carry both actual adjacency side memories across the accepted graph/head
call. This is a caller frame, not another row or tree implementation. -/
namespace DynamicLexBFS.PaperActiveJoinHead
open PaperHashBuckets PaperLinearCursor PaperVerifierMeter

structure State where
  banks : PaperBankProgram.Stores
  tree : PaperTreeWordState.State
  position : PaperLinearDictionary.State
  outgoing : PaperRowWordModel.Native
  incoming : PaperRowWordModel.Native

def head (state : State) : PaperHeadMean.State := ⟨state.tree,state.position,state.banks .incoming⟩

structure Frame {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (state : State) (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat)
    (bounds : Nat → Option Nat) : Prop where
  tree : PaperTreeWordState.Post bits seed tr tc state.tree tree (fun _ => false) (fun _ => false) bounds
  position : PaperLinearDictionary.Model seed state.position pr
  position_cursor : state.position.cursor=pc
  banks : PaperBankProgram.Models seed state.banks records cursors
  outgoing : state.outgoing=PaperRowWordModel.native graph.outgoing
  incoming : state.incoming=PaperRowWordModel.native graph.incoming

def run {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let outgoing := PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins x y old.outgoing) (old.banks .outgoing)
  let incoming := PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins y x old.incoming) (old.banks .incoming)
  let changed := PaperHeadMean.run bits ins r x y incoming.value.1 seed {head old with incoming := incoming.value.2}
  ⟨⟨PaperBankProgram.put (PaperBankProgram.put old.banks .outgoing outgoing.value.2) .incoming changed.value.incoming,
      changed.value.tree,changed.value.position,outgoing.value.1,incoming.value.1⟩,
    units outgoing+units incoming+units changed+256,0⟩

theorem projection {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : State) :
    let given := PaperHeadMean.editRun bits ins r x y old.outgoing old.incoming seed (old.banks .outgoing) (head old)
    let result := run bits ins r x y seed old
    (result.value.outgoing,result.value.banks .outgoing,head result.value)=given.value ∧
    units result=units given+128 := by
  refine ⟨rfl,?_⟩
  simp only [run,PaperHeadMean.editRun,head,units]

theorem correct_mean_with_rows {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (bounds : Nat → Option Nat)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → State)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hkeep : y∉pre++[x])
    (hg : PaperGraphIndex.Model E graph)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) state.tree graph bounds)
    (hposition : PaperPositionWordModel.Rep bits pr state.base.core.globalOrder.position)
    (hclosed : PaperTreeWordState.Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (horep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing) (hoc : PaperRowWordModel.Closed bits graph.outgoing)
    (hirep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) (hic : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hx : x<2^bits) (hy : y<2^bits)
    (hno : graph.outgoing.nextId+1<2^bits) (hni : graph.incoming.nextId+1<2^bits)
    (hnc : state.tree.children.nextId+4<2^bits) (hnr : state.tree.roots.nextId+2<2^bits)
    (hl : (state.tree.level x).getD 0+1<2^bits) (troom : PaperTreeCallGrowth.Room width tr 32)
    (proom : pr.length+2*(PaperGraphRead.row (PaperGraphIndex.edit ins graph x y).value.incoming y).value.length+4<2^(width-2))
    (oroom : (records .outgoing).length+6<2^(width-2)) (iroom : (records .incoming).length+8<2^(width-2)) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let changed := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value
    ∃ nr nc npc br bc,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits (br .outgoing) edited.outgoing ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits (br .incoming) edited.incoming ∧ PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr nr 32 ∧ PaperTreeWordState.Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      br .certificate=records .certificate ∧ br .done=records .done ∧
      (∀ bank,(br bank).length≤(records bank).length+6) ∧
      (∀ seed,Frame bits seed nr nc pr npc br bc (run bits ins r x y seed (old seed)).value changed edited bounds) ∧
      PaperAffineHash.mean (fun seed => units (run bits ins r x y seed (old seed)))≤
        2147483648*((PaperGraphRead.row edited.incoming y).value.length+1)*PaperAffineHash.samples width ∧
      br .outgoing=(PaperRequestProgram.meaning
        (PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing))
        (cursors .outgoing) (records .outgoing)).records ∧
      br .incoming=(PaperRequestProgram.meaning
        (PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming))
        (cursors .incoming) (records .incoming)).records := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let changed := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value
  let oldHead := fun seed => head (old seed)
  have given : ∀ seed,PaperHeadMean.Frame bits seed tr tc pr pc (records .incoming) (cursors .incoming)
      (oldHead seed) state.tree bounds := by
    intro seed;exact ⟨(hold seed).tree,(hold seed).position,(hold seed).position_cursor,
      ((hold seed).banks .incoming).1,((hold seed).banks .incoming).2⟩
  have pointer := PaperFirstHitWordState.position_words (width:=width) bits
    (PaperAffineHash.sample width 0 0) (old (PaperAffineHash.sample width 0 0)).position pr
    state.base.core.globalOrder.position (hold _).position hposition
  have accepted := PaperHeadMean.edit_correct_mean bits ins E r x y V pre post state graph bounds tr tc pr
    (records .outgoing) (records .incoming) pc (cursors .outgoing) (cursors .incoming) oldHead
    (fun seed => (old seed).banks .outgoing) hm hkeep hg given
    (fun seed => ((hold seed).banks .outgoing).1) (fun seed => ((hold seed).banks .outgoing).2)
    hposition pointer hclosed horep hoc hirep hic hw hb hr hx hy hno hni hnc hnr hl troom proom oroom iroom
  obtain ⟨nr,nc,npc,nic,graphModel,outRep,outClosed,inRep,inClosed,growth,closed,postHead,meanHead⟩ := accepted
  let po := PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing)
  let pi := PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming)
  let os := PaperRequestProgram.meaning po (cursors .outgoing) (records .outgoing)
  let is := PaperRequestProgram.meaning pi (cursors .incoming) (records .incoming)
  let br := PaperBankProgram.put (PaperBankProgram.put records .outgoing os.records) .incoming is.records
  let bc := PaperBankProgram.put (PaperBankProgram.put cursors .outgoing os.cursor) .incoming nic
  have edits := PaperRowWordMean.graph_edit_mean bits ins E graph x y (records .outgoing) (records .incoming)
    (cursors .outgoing) (cursors .incoming) (fun seed => (old seed).banks .outgoing) (fun seed => (old seed).banks .incoming)
    (fun seed => ((hold seed).banks .outgoing).1) (fun seed => ((hold seed).banks .outgoing).2)
    (fun seed => ((hold seed).banks .incoming).1) (fun seed => ((hold seed).banks .incoming).2)
    hg horep hoc hirep hic (by omega) hx hy hno hni oroom (by omega)
  have outgoingLaw := PaperRequestMean.correct_mean (by omega : 2≤width) po
    (fun seed => (old seed).banks .outgoing) (cursors .outgoing) (records .outgoing)
    (fun seed => ((hold seed).banks .outgoing).1) (fun seed => ((hold seed).banks .outgoing).2)
    (by have a : os.calls≤6 := edits.2.1.calls;change (records .outgoing).length+os.calls<_;omega)
  have frame : ∀ seed,Frame bits seed nr nc pr npc br bc (run bits ins r x y seed (old seed)).value changed edited bounds := by
    intro seed
    have projected := projection bits ins r x y seed (old seed)
    have outSide := (hold seed).outgoing
    have inSide := (hold seed).incoming
    rw [outSide,inSide] at projected
    have observed := (postHead seed).2.2
    have sameHead := congrArg (fun q => q.2.2) projected.1
    rw [←sameHead] at observed
    have side : (run bits ins r x y seed (old seed)).value.incoming=PaperRowWordModel.native edited.incoming := by
      change (PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins y x (old seed).incoming)
        ((old seed).banks .incoming)).value.1=_
      rw [inSide];exact (edits.2.2.2.1 seed).2.2.2
    refine ⟨observed.tree,observed.position,observed.position_cursor,?_,?_,side⟩
    · intro bank
      cases bank with
      | certificate => exact (hold seed).banks .certificate
      | done => exact (hold seed).banks .done
      | outgoing =>
        change PaperLinearDictionary.Model seed
            (PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins x y (old seed).outgoing)
              ((old seed).banks .outgoing)).value.2 os.records ∧
          (PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins x y (old seed).outgoing)
              ((old seed).banks .outgoing)).value.2.cursor=os.cursor
        rw [outSide]
        exact ⟨(outgoingLaw.1 seed).1,(outgoingLaw.1 seed).2.2⟩
      | incoming =>
        exact ⟨observed.incoming,observed.incoming_cursor⟩
    · exact (congrArg Prod.fst projected.1).trans (postHead seed).1
  have recordGrowth : ∀ bank,(br bank).length≤(records bank).length+6 := by
    intro bank
    have a := PaperTreeWordState.client_growth po (cursors .outgoing) (records .outgoing) ((hold (PaperAffineHash.sample width 0 0)).banks .outgoing).1.words
    have b := PaperTreeWordState.client_growth pi (cursors .incoming) (records .incoming) ((hold (PaperAffineHash.sample width 0 0)).banks .incoming).1.words
    have ac : os.calls≤6 := edits.2.1.calls
    have bc : is.calls≤6 := edits.2.2.1.calls
    cases bank with
    | certificate => exact Nat.le_add_right _ 6
    | done => exact Nat.le_add_right _ 6
    | outgoing => exact Nat.le_trans a (Nat.add_le_add_left ac _)
    | incoming => exact Nat.le_trans b (Nat.add_le_add_left bc _)
  refine ⟨nr,nc,npc,br,bc,graphModel,outRep,outClosed,inRep,inClosed,growth,closed,rfl,rfl,recordGrowth,frame,?_,rfl,rfl⟩
  have cost : (fun seed => units (run bits ins r x y seed (old seed)))=
      (fun seed => units (PaperHeadMean.editRun bits ins r x y (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) seed ((old seed).banks .outgoing) (oldHead seed))+128) := by
    funext seed
    have h := (projection bits ins r x y seed (old seed)).2
    rw [(hold seed).outgoing,(hold seed).incoming] at h
    exact h
  rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
  have allowance : 1073741824*((PaperGraphRead.row edited.incoming y).value.length+1)+128≤
      2147483648*((PaperGraphRead.row edited.incoming y).value.length+1) := by omega
  rw [Nat.mul_comm (PaperAffineHash.samples width) 128]
  exact Nat.le_trans (Nat.add_le_add_right meanHead _) (by simpa only [Nat.add_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) allowance)

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (bounds : Nat → Option Nat)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → State)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hkeep : y∉pre++[x])
    (hg : PaperGraphIndex.Model E graph)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) state.tree graph bounds)
    (hposition : PaperPositionWordModel.Rep bits pr state.base.core.globalOrder.position)
    (hclosed : PaperTreeWordState.Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (horep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing) (hoc : PaperRowWordModel.Closed bits graph.outgoing)
    (hirep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) (hic : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hx : x<2^bits) (hy : y<2^bits)
    (hno : graph.outgoing.nextId+1<2^bits) (hni : graph.incoming.nextId+1<2^bits)
    (hnc : state.tree.children.nextId+4<2^bits) (hnr : state.tree.roots.nextId+2<2^bits)
    (hl : (state.tree.level x).getD 0+1<2^bits) (troom : PaperTreeCallGrowth.Room width tr 32)
    (proom : pr.length+2*(PaperGraphRead.row (PaperGraphIndex.edit ins graph x y).value.incoming y).value.length+4<2^(width-2))
    (oroom : (records .outgoing).length+6<2^(width-2)) (iroom : (records .incoming).length+8<2^(width-2)) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let changed := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value
    ∃ nr nc npc br bc,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits (br .outgoing) edited.outgoing ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits (br .incoming) edited.incoming ∧ PaperRowWordModel.Closed bits edited.incoming ∧
      PaperTreeCallGrowth.Growth tr nr 32 ∧ PaperTreeWordState.Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      br .certificate=records .certificate ∧ br .done=records .done ∧
      (∀ bank,(br bank).length≤(records bank).length+6) ∧
      (∀ seed,Frame bits seed nr nc pr npc br bc (run bits ins r x y seed (old seed)).value changed edited bounds) ∧
      PaperAffineHash.mean (fun seed => units (run bits ins r x y seed (old seed)))≤
        2147483648*((PaperGraphRead.row edited.incoming y).value.length+1)*PaperAffineHash.samples width := by
  obtain ⟨nr,nc,npc,br,bc,hm',out,oc,inc,ic,growth,hc,cert,done,more,post,mean,_,_⟩ :=
    correct_mean_with_rows bits ins E r x y V pre post state graph bounds tr tc pr pc records cursors old hm hkeep hg hold
      hposition hclosed horep hoc hirep hic hw hb hr hx hy hno hni hnc hnr hl troom proom oroom iroom
  exact ⟨nr,nc,npc,br,bc,hm',out,oc,inc,ic,growth,hc,cert,done,more,post,mean⟩

end DynamicLexBFS.PaperActiveJoinHead
