module
public import PaperWholeSpaceEntryInvariant
public import PaperRawEntryEdit

@[expose] public section

set_option maxRecDepth 2048

/-! D4.2. An inert branch changes only the adjacency rows. The completed
certificate, tree and rank/position state remain valid for the new graph. -/
namespace DynamicLexBFS.PaperWholeSpaceInertEntry
open Completion PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperLinearCursor PaperWholeSpaceGraphInventory

private theorem row_present (row : CircularIndex.State Nat Nat) (E : Nat → Nat → Bool) (u v : Nat)
    (model : PaperGraphIndex.Rows row E) : (row.index u v).isSome=E u v := by
  obtain ⟨rows,represented,keys⟩ := model
  have found := (CircularIndexValues.contains_correct_cost row rows represented u v).1
  cases hi : (row.index u v).isSome <;> cases he : E u v <;> simp_all [CircularIndexValues.contains]

private theorem row_noop {width : Nat} (bits : Nat) (ins : Bool) (p v : Nat)
    (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (represented : PaperRowWordModel.Rep bits records state) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (same : (state.index p v).isSome=ins) :
    (PaperRequestProgram.meaning (PaperRowWordProgram.program width bits ins p v (PaperRowWordModel.native state))
      c records).records=records := by
  have index := PaperRowWordModel.get_index (width:=width) bits p v records state c represented hw hp hv
  cases ins <;> cases hs : state.index p v <;>
    simp_all only [Option.isSome_none,Option.isSome_some,Bool.true_eq_false,Bool.false_eq_true,
      PaperRowWordProgram.program,PaperRequestBind.meaning_charge,PaperRequestBind.meaning_bind,PaperRequestProgram.meaning]

theorem edited_row_keys {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (V : List Nat)
    (x y : Nat) (graph : PaperGraphIndex.State Nat) (model : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (records : Records) (cursors : Cursors)
    (out : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits) :
    let outgoing := PaperRequestProgram.meaning
      (PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing))
      (cursors .outgoing) (records .outgoing)
    let incoming := PaperRequestProgram.meaning
      (PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming))
      (cursors .incoming) (records .incoming)
    OnlyRows bits V outgoing.records ∧ OnlyRows bits V incoming.records := by
  dsimp only
  by_cases equal : E x y=ins
  · have eout := row_noop (width:=width) bits ins x y (records .outgoing) graph.outgoing (cursors .outgoing)
      out hw hx hy ((row_present graph.outgoing E x y model.1).trans equal)
    have einc := row_noop (width:=width) bits ins y x (records .incoming) graph.incoming (cursors .incoming)
      inc hw hy hx ((row_present graph.incoming (fun p v => E v p) y x model.2).trans equal)
    rw [eout,einc]
    exact ⟨outKeys,inKeys⟩
  · have opposed : E x y = !ins := by cases ins <;> cases h : E x y <;> simp_all
    have endpoints := PaperGraphSupport.changed_endpoints ins E x y V support insert opposed
    exact ⟨edit_only bits V ins x y (records .outgoing) graph.outgoing (cursors .outgoing) out hw hx hy endpoints.1 outKeys,
      edit_only bits V ins y x (records .incoming) graph.incoming (cursors .incoming) inc hw hy hx endpoints.2 inKeys⟩

def execute {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperRawEntryProgram.State) : Result PaperRawEntryProgram.State :=
  let edited := PaperRawEntryProgram.edit bits ins x y seed old.core.fields
  ⟨{old with core := {old.core with fields := edited.value}},units edited,0⟩

theorem execute_with_certificate {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : PaperGraphSupport.Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (idle : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (nextOut : source.graph.outgoing.nextId+1<2^bits) (nextIn : source.graph.incoming.nextId+1<2^bits)
    (outRoom : (records .outgoing).length+6<2^(width-2)) (inRoom : (records .incoming).length+6<2^(width-2)) :
    let next : PaperGrowingStored.State Nat := ⟨(PaperGraphIndex.edit ins source.graph x y).value,source.bfs⟩
    let call := fun seed => execute bits ins x y seed (old seed)
    ∃ nr nc,
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V order next nr pr bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤33554432*PaperAffineHash.samples width ∧ nr .certificate=records .certificate := by
  obtain ⟨live,stored⟩ := inv.stored
  have sem := PaperRawEntryEdit.correct_mean_with_rows bits ins E x y source.bfs.base.base.tree source.graph inv.logical.1
    bounds tr tc pr pc records cursors (fun seed => (old seed).core.fields) (fun seed => (hold seed).fields)
    stored.word.outgoing inv.outgoing stored.word.incoming inv.incoming hw hx hy nextOut nextIn outRoom inRoom
  obtain ⟨nr,nc,graph,orep,oc,irep,ic,other,actual,_,mean,oEq,iEq⟩ := sem
  have cert : nr .certificate=records .certificate := other .certificate (by decide) (by decide)
  have done : nr .done=records .done := other .done (by decide) (by decide)
  have adj := edited_row_keys (width:=width) bits ins E V x y source.graph inv.logical.1 support insert records cursors
    stored.word.outgoing stored.word.incoming inv.outgoingKeys inv.incomingKeys hw hx hy
  have kept := PaperFrontend.idle_ahead ins E x y source.bfs.base.base.base.core.globalOrder order
    inv.logical.2.1.core.core.core.core.globalOrder idle
  have logic := (PaperInertState.model_transport E (Dynamic.update ins E x y) r V order source.bfs.base inv.logical.2.1 hr hn kept).1
  refine ⟨nr,nc,?_,?_,?_,cert⟩
  · refine ⟨⟨graph,logic,inv.logical.2.2⟩,⟨live,⟨?_,stored.live,?_,?_⟩⟩,?_,?_,?_,
      inv.position,inv.positionKeys,inv.positionCount,inv.tree,oc,ic,?_,?_,inv.labels⟩
    · exact ⟨cert.symm ▸ stored.word.certificate,stored.word.closed,done.symm ▸ stored.word.done,
        stored.word.done_closed,stored.word.visited,orep,irep⟩
    · rw [cert]; exact stored.owned
    · rw [cert]; exact stored.legal
    · unfold PaperWholeSpaceStoredFinish.CertificateInventory at ⊢
      rw [cert]; exact inv.inventory
    · rw [cert]; exact inv.scratch
    · rw [done]; exact inv.doneKeys
    · rw [oEq]; exact adj.1
    · rw [iEq]; exact adj.2
  · intro seed
    exact ⟨actual seed,(hold seed).native⟩
  · refine Nat.le_trans (Nat.le_of_eq ?_) mean
    congr 1

theorem execute_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : PaperGraphSupport.Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (idle : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (nextOut : source.graph.outgoing.nextId+1<2^bits) (nextIn : source.graph.incoming.nextId+1<2^bits)
    (outRoom : (records .outgoing).length+6<2^(width-2)) (inRoom : (records .incoming).length+6<2^(width-2)) :
    let next : PaperGrowingStored.State Nat := ⟨(PaperGraphIndex.edit ins source.graph x y).value,source.bfs⟩
    let call := fun seed => execute bits ins x y seed (old seed)
    ∃ nr nc,
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V order next nr pr bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤33554432*PaperAffineHash.samples width := by
  obtain ⟨nr,nc,invariant,actual,mean,_⟩ :=
    execute_with_certificate (width:=width) bits ins E r x y V order source hr hn support insert idle
      tr tc pr pc records cursors bounds old hold inv hw hx hy nextOut nextIn outRoom inRoom
  exact ⟨nr,nc,invariant,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceInertEntry
