module
public import PaperWholeSpaceDispatch
public import PaperWholeSpaceInertEntry

@[expose] public section

set_option maxRecDepth 2048

/-! D4 / LEX:thm:correct and LEX:thm:complexity. Preserve the whole entry
invariant through the actual inert dispatcher, including the guard's
returned cursors and its same-seed cost. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open Completion PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperLinearCursor

theorem execute_inert_with_certificate {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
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
    (outRoom : (records .outgoing).length+6<2^(width-2)) (inRoom : (records .incoming).length+6<2^(width-2))
    (positionRoom : pr.length+1<2^(width-2)) :
    let next : PaperGrowingStored.State Nat := ⟨(PaperGraphIndex.edit ins source.graph x y).value,source.bfs⟩
    let call := fun seed => execute bits ins r x y seed (old seed)
    ∃ nr nc gpc,
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V order next nr pr bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr gpc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤67108864*PaperAffineHash.samples width ∧ nr .certificate=records .certificate := by
  let guard := fun seed => PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields
  let prepared := fun seed => {(old seed) with core := {(old seed).core with fields := (guard seed).value.2}}
  obtain ⟨gc,gpc,replies,probeMean⟩ := PaperRawEntryProbe.correct_mean bits ins E x y source.bfs.base.base.tree source.graph
    source.bfs.base.base.base.core.globalOrder.position inv.logical.1 bounds tr tc pr pc records cursors
    (fun seed => (old seed).core.fields) (fun seed => (hold seed).fields) inv.position (PaperWholeSpaceEntry.raw inv).machine.outgoing
    hw hx hy (by omega) positionRoom
  have represented (seed : PaperAffineHash.Seed width) :
      PaperRawEntryModel.Represented bits seed tr tc pr gpc records gc (prepared seed) source bounds :=
    ⟨(replies seed).1,(hold seed).native⟩
  obtain ⟨nr,nc,invariant,returned,editMean,certificate⟩ := PaperWholeSpaceInertEntry.execute_with_certificate bits ins E r x y V order source
    hr hn support insert idle tr tc pr gpc records gc bounds prepared represented inv hw hx hy nextOut nextIn outRoom inRoom
  let edit := fun seed => PaperWholeSpaceInertEntry.execute bits ins x y seed (prepared seed)
  have execution (seed : PaperAffineHash.Seed width) :
      execute bits ins r x y seed (old seed) = ⟨(edit seed).value,units (guard seed)+units (edit seed)+256,0⟩ := by
    have chosen : (guard seed).value.1=true := (replies seed).2.trans idle
    have reply : (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=true := chosen
    simp only [execute,reply,ite_true,edit,PaperWholeSpaceInertEntry.execute,prepared,guard,units,Nat.add_zero]
  refine ⟨nr,nc,gpc,invariant,?_,?_,certificate⟩
  · intro seed
    dsimp only
    rw [execution seed]
    exact returned seed
  · have charges : (fun seed => units (execute bits ins r x y seed (old seed))) =
        (fun seed => units (guard seed)+units (edit seed)+256) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    rw [charges,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    change PaperAffineHash.mean (fun seed => units (guard seed))≤4194304*PaperAffineHash.samples width at probeMean
    change PaperAffineHash.mean (fun seed => units (edit seed))≤33554432*PaperAffineHash.samples width at editMean
    omega

theorem execute_inert_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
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
    (outRoom : (records .outgoing).length+6<2^(width-2)) (inRoom : (records .incoming).length+6<2^(width-2))
    (positionRoom : pr.length+1<2^(width-2)) :
    let next : PaperGrowingStored.State Nat := ⟨(PaperGraphIndex.edit ins source.graph x y).value,source.bfs⟩
    let call := fun seed => execute bits ins r x y seed (old seed)
    ∃ nr nc gpc,
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V order next nr pr bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr gpc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤67108864*PaperAffineHash.samples width := by
  obtain ⟨nr,nc,gpc,invariant,actual,mean,_⟩ :=
    execute_inert_with_certificate (width:=width) bits ins E r x y V order source hr hn support insert idle
      tr tc pr pc records cursors bounds old hold inv hw hx hy nextOut nextIn outRoom inRoom positionRoom
  exact ⟨nr,nc,gpc,invariant,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceDispatch
