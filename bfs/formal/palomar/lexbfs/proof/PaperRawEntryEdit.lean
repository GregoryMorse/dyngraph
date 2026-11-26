module
public import PaperRawEntryFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! RAW_ENTRY_TARGETS.json: the inert branch executes both existing row
edits on the actual returned graph banks. Its certificate, scratch, tree,
positions and native order registers are preserved. No scan is hidden in
this frame; actual row operations and their mean are already proved. -/
namespace DynamicLexBFS.PaperRawEntryEdit
open PaperVerifierMeter PaperHashBuckets PaperLinearCursor PaperActiveJoinHead PaperBankProgram

attribute [local irreducible] PaperRequestProgram.run

theorem correct_mean_with_rows {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) tree graph bounds)
    (outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (incoming : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (outRoom : (records .outgoing).length+6<2^(width-2))
    (inRoom : (records .incoming).length+6<2^(width-2)) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    ∃ nr nc,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits (nr .outgoing) edited.outgoing ∧
      PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits (nr .incoming) edited.incoming ∧
      PaperRowWordModel.Closed bits edited.incoming ∧
      (∀ bank,bank≠.outgoing → bank≠.incoming → nr bank=records bank) ∧
      (∀ seed,Frame bits seed tr tc pr pc nr nc (PaperRawEntryProgram.edit bits ins x y seed (old seed)).value tree edited bounds) ∧
      (∀ bank,(nr bank).length≤(records bank).length+6) ∧
      PaperAffineHash.mean (fun seed => units (PaperRawEntryProgram.edit bits ins x y seed (old seed)))≤
        33554432*PaperAffineHash.samples width ∧
      nr .outgoing=(PaperRequestProgram.meaning
        (PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing))
        (cursors .outgoing) (records .outgoing)).records ∧
      nr .incoming=(PaperRequestProgram.meaning
        (PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming))
        (cursors .incoming) (records .incoming)).records := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let po := PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing)
  let pi := PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming)
  let vo := PaperRequestProgram.meaning po (cursors .outgoing) (records .outgoing)
  let vi := PaperRequestProgram.meaning pi (cursors .incoming) (records .incoming)
  let a := fun seed => PaperRequestProgram.run seed po ((old seed).banks .outgoing)
  let b := fun seed => PaperRequestProgram.run seed pi ((old seed).banks .incoming)
  have checked := PaperRowWordMean.graph_edit_mean (width:=width) bits ins E graph x y
    (records .outgoing) (records .incoming) (cursors .outgoing) (cursors .incoming)
    (fun seed => (old seed).banks .outgoing) (fun seed => (old seed).banks .incoming)
    (fun seed => ((hold seed).banks .outgoing).1) (fun seed => ((hold seed).banks .outgoing).2)
    (fun seed => ((hold seed).banks .incoming).1) (fun seed => ((hold seed).banks .incoming).2)
    hg outgoing outClosed incoming inClosed hw hx hy nextOut nextIn outRoom inRoom
  obtain ⟨model,postO,postI,actual,mean⟩ := checked
  have cursorO := PaperRequestMean.correct_mean (by omega : 2≤width) po
    (fun seed => (old seed).banks .outgoing) (cursors .outgoing) (records .outgoing)
    (fun seed => ((hold seed).banks .outgoing).1) (fun seed => ((hold seed).banks .outgoing).2)
    (by have calls : vo.calls≤6 := postO.calls;change (records .outgoing).length+vo.calls<2^(width-2);omega)
  have cursorI := PaperRequestMean.correct_mean (by omega : 2≤width) pi
    (fun seed => (old seed).banks .incoming) (cursors .incoming) (records .incoming)
    (fun seed => ((hold seed).banks .incoming).1) (fun seed => ((hold seed).banks .incoming).2)
    (by have calls : vi.calls≤6 := postI.calls;change (records .incoming).length+vi.calls<2^(width-2);omega)
  let nr := put (put records .outgoing vo.records) .incoming vi.records
  let nc := put (put cursors .outgoing vo.cursor) .incoming vi.cursor
  have execution (seed : PaperAffineHash.Seed width) :
      PaperRawEntryProgram.edit bits ins x y seed (old seed)=
        ⟨{old seed with
          banks := put (put (old seed).banks .outgoing (a seed).value.2) .incoming (b seed).value.2,
          outgoing := (a seed).value.1,incoming := (b seed).value.1},units (a seed)+units (b seed)+256,0⟩ := by
    unfold PaperRawEntryProgram.edit
    rw [(hold seed).outgoing,(hold seed).incoming]
  have growO : vo.records.length≤(records .outgoing).length+6 := by
    have growth := PaperTreeWordState.client_growth po (cursors .outgoing) (records .outgoing)
      ((hold (PaperAffineHash.sample width 0 0)).banks .outgoing).1.words
    change vo.records.length≤(records .outgoing).length+vo.calls at growth
    have calls : vo.calls≤6 := postO.calls
    omega
  have growI : vi.records.length≤(records .incoming).length+6 := by
    have growth := PaperTreeWordState.client_growth pi (cursors .incoming) (records .incoming)
      ((hold (PaperAffineHash.sample width 0 0)).banks .incoming).1.words
    change vi.records.length≤(records .incoming).length+vi.calls at growth
    have calls : vi.calls≤6 := postI.calls
    omega
  refine ⟨nr,nc,model,postO.represented,postO.closed,postI.represented,postI.closed,?_,?_,?_,?_,rfl,rfl⟩
  · intro bank notOut notIn
    simp only [nr,put,ite_eq_right notIn,ite_eq_right notOut]
  · intro seed
    rw [execution seed]
    refine ⟨(hold seed).tree,(hold seed).position,(hold seed).position_cursor,?_,(actual seed).2.1,(actual seed).2.2.2⟩
    intro bank
    cases bank with
    | outgoing => exact ⟨(actual seed).1,(cursorO.1 seed).2.2⟩
    | incoming => exact ⟨(actual seed).2.2.1,(cursorI.1 seed).2.2⟩
    | certificate => exact (hold seed).banks .certificate
    | done => exact (hold seed).banks .done
  · intro bank
    cases bank with
    | outgoing => exact growO
    | incoming => exact growI
    | certificate => change (records .certificate).length≤(records .certificate).length+6;omega
    | done => change (records .done).length≤(records .done).length+6;omega
  · have cost : (fun seed => units (PaperRawEntryProgram.edit bits ins x y seed (old seed)))=
        (fun seed => units (a seed)+units (b seed)+256) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    change PaperAffineHash.mean (fun seed => units (a seed)+units (b seed)+64)≤16777216*PaperAffineHash.samples width at mean
    rw [PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant] at mean
    omega

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) tree graph bounds)
    (outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (incoming : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (outRoom : (records .outgoing).length+6<2^(width-2))
    (inRoom : (records .incoming).length+6<2^(width-2)) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    ∃ nr nc,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits (nr .outgoing) edited.outgoing ∧
      PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits (nr .incoming) edited.incoming ∧
      PaperRowWordModel.Closed bits edited.incoming ∧
      (∀ bank,bank≠.outgoing → bank≠.incoming → nr bank=records bank) ∧
      (∀ seed,Frame bits seed tr tc pr pc nr nc (PaperRawEntryProgram.edit bits ins x y seed (old seed)).value tree edited bounds) ∧
      (∀ bank,(nr bank).length≤(records bank).length+6) ∧
      PaperAffineHash.mean (fun seed => units (PaperRawEntryProgram.edit bits ins x y seed (old seed)))≤
        33554432*PaperAffineHash.samples width := by
  obtain ⟨nr,nc,graphModel,out,oc,inc,ic,frame,returns,growth,mean,_,_⟩ :=
    correct_mean_with_rows bits ins E x y tree graph hg bounds tr tc pr pc records cursors old hold
      outgoing outClosed incoming inClosed hw hx hy nextOut nextIn outRoom inRoom
  exact ⟨nr,nc,graphModel,out,oc,inc,ic,frame,returns,growth,mean⟩

end DynamicLexBFS.PaperRawEntryEdit
