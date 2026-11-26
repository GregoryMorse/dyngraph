module
public import PaperWholeSpaceActiveEntry
public import PaperRawEntryProbe

@[expose] public section

set_option maxRecDepth 2048

/-! D4.2 and LEX:extra:registration. Execute registration and the real
adjacency/position guard before dispatch. The active arm consumes the
represented heap and row handles and returns their updated values. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open Completion PaperVerifierMeter PaperBankProgram PaperHashBuckets PaperLinearCursor

def cut {width : Nat} (bits x : Nat) (seed : PaperAffineHash.Seed width)
    (before : PaperRawEntryProgram.State) : Result (Nat × PaperRawEntryProgram.State) :=
  let seen := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) before.core.fields.position
  let after := {before with core := {before.core with fields := {before.core.fields with position := seen.value.2}}}
  ⟨(seen.value.1.getD 0,after),units seen+64,0⟩

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat) (seed : PaperAffineHash.Seed width)
    (before : PaperRawEntryProgram.State) : Result PaperRawEntryProgram.State :=
  let guard := PaperRawEntryProgram.probe bits ins x y seed before.core.fields
  let prepared := {before with core := {before.core with fields := guard.value.2}}
  if guard.value.1 then
    let edit := PaperRawEntryProgram.edit bits ins x y seed prepared.core.fields
    ⟨{prepared with core := {prepared.core with fields := edit.value}},units guard+units edit+256,0⟩
  else
    let pivot := cut bits x seed prepared
    let state := pivot.value.2
    let changed := PaperWholeSpaceActivePublish.execute bits ins r x y pivot.value.1 state.core.count state.registered
      state.core.nextNode state.core.nextSlot state.tip state.core.links state.core.rank state.boundaries seed state.core.fields
    ⟨PaperWholeSpaceActivePublish.toEntry state.registered changed.value,units guard+units pivot+units changed+256,0⟩

def step {width : Nat} (bits r : Nat) (action : PaperGrowingStored.Action Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) : Result PaperRawEntryProgram.State :=
  match action with
  | .register v => PaperRawEntryProgram.registrations bits [v] seed old
  | .arc ins x y =>
    let added := PaperRawEntryProgram.registrations bits (if ins then [x,y] else []) seed old
    let result := execute bits ins r x y seed added.value
    ⟨result.value,units added+units result,0⟩

theorem cut_returns {width : Nat} (bits x : Nat) (source : PaperGrowingStored.State Nat)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (position : PaperPositionWordModel.Rep bits pr source.bfs.base.base.base.core.globalOrder.position)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (room : pr.length+1<2^(width-2)) :
    ∃ nc,
      (∀ seed, (cut bits x seed (old seed)).value.1=(source.bfs.base.base.base.core.globalOrder.position x).getD 0 ∧
        PaperRawEntryModel.Represented bits seed tr tc pr nc records cursors
          (cut bits x seed (old seed)).value.2 source bounds) ∧
      PaperAffineHash.mean (fun seed => units (cut bits x seed (old seed)))≤1048576*PaperAffineHash.samples width := by
  let client := PaperPrefixScanWord.read width bits x
  let view := PaperRequestProgram.meaning client pc pr
  let query := fun seed => PaperRequestProgram.run seed client (old seed).core.fields.position
  have answer := PaperPrefixScanWord.read_correct (width:=width) bits x pr
    source.bfs.base.base.base.core.globalOrder.position pc position hw hx
  have bound : pr.length+view.calls<2^(width-2) := by
    change pr.length+(PaperRequestProgram.meaning client pc pr).calls<2^(width-2)
    rw [answer]
    exact room
  have result := PaperRequestMean.correct_mean (by omega : 2≤width) client
    (fun seed => (old seed).core.fields.position) pc pr (fun seed => (hold seed).fields.position)
    (fun seed => (hold seed).fields.position_cursor) bound
  let nc := PaperLinearPolicy.choose pc pr.length
  refine ⟨nc,?_,?_⟩
  · intro seed
    have returned := (result.1 seed)
    change PaperLinearDictionary.Model seed (query seed).value.2 view.records ∧
      (query seed).value.1=view.answer ∧ (query seed).value.2.cursor=view.cursor at returned
    change PaperRequestProgram.meaning client pc pr=⟨source.bfs.base.base.base.core.globalOrder.position x,pr,nc,64,1⟩ at answer
    have keys : view.records=pr := congrArg (fun v : PaperRequestProgram.View (Option Nat) => v.records) answer
    have got : view.answer=source.bfs.base.base.base.core.globalOrder.position x := congrArg (fun v : PaperRequestProgram.View (Option Nat) => v.answer) answer
    have cursor : view.cursor=nc := congrArg (fun v : PaperRequestProgram.View (Option Nat) => v.cursor) answer
    rw [keys,got,cursor] at returned
    refine ⟨congrArg (fun v => v.getD 0) returned.2.1,⟨?_,(hold seed).native⟩⟩
    exact ⟨(hold seed).fields.tree,returned.1,returned.2.2,(hold seed).fields.banks,(hold seed).fields.outgoing,
      (hold seed).fields.incoming⟩
  · have eq : (fun seed => units (cut bits x seed (old seed)))=(fun seed => units (query seed)+64) := by
      funext seed
      exact Nat.add_zero _
    rw [eq,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
    have cost := result.2
    change PaperAffineHash.mean (fun seed => units (query seed))≤
      ((PaperRequestProgram.meaning client pc pr).words+262144*((PaperRequestProgram.meaning client pc pr).calls+1))*
        PaperAffineHash.samples width at cost
    rw [answer] at cost
    refine Nat.le_trans (Nat.add_le_add_right cost _) ?_
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    change (64+262144*(1+1)+64 : Nat) ≤ 1048576
    decide

end DynamicLexBFS.PaperWholeSpaceDispatch
