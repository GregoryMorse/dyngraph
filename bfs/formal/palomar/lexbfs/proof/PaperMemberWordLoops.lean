module
public import PaperMemberWordCorrect

@[expose] public section

/-! Actual finite transfer/seeding loops. Syntax and meters are proof data;
the concrete request execution is tail-iterative and keeps no trace log. -/
namespace DynamicLexBFS.PaperMemberWordLoops
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperMemberWordModel PaperMemberWordLinks PaperMemberWordProgram PaperMemberWordCorrect PaperVerifierMeter

def batch (width bits : Nat) (inserting : Bool) (target : Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | v::rest => charge 64 (bind (program width bits (if inserting then .insert else .move) v target)
      (fun _ => batch width bits inserting target rest))

def batchSource (inserting : Bool) (target : Nat) : List Nat → IndexedCells.State Nat → Result (IndexedCells.State Nat)
  | [],state => ⟨state,64,0⟩
  | v::rest,state =>
    let first := source (if inserting then .insert else .move) state v target
    let last := batchSource inserting target rest first.value
    ⟨last.value,first.words+last.words+64,first.requests+last.requests⟩

theorem transfer_source (target : Nat) (vs : List Nat) (state : IndexedCells.State Nat) :
    batchSource false target vs state=PaperRecordingCells.transfer target vs state := by
  induction vs generalizing state with
  | nil => rfl
  | cons v rest ih => simp only [batchSource,Bool.false_eq_true,ite_false,source,PaperRecordingCells.transfer,ih]

theorem seeding_source (target : Nat) (vs : List Nat) (state : IndexedCells.State Nat) :
    batchSource true target vs state=PaperRecordingCells.insertMany target vs state := by
  induction vs generalizing state with
  | nil => rfl
  | cons v rest ih => simp only [batchSource,ite_true,source,PaperRecordingCells.insertMany,ih]

theorem batch_correct {width : Nat} (bits : Nat) (inserting : Bool) (target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : ∀ v,v∈vs → Vertex bits v) (htarget : Cell bits target) :
    Matches bits records (meaning (batch width bits inserting target vs) c records) (batchSource inserting target vs state) := by
  induction vs generalizing records state c with
  | nil => exact ⟨hm,hc,rfl,rfl,keeps_refl _ _⟩
  | cons v rest ih =>
    let p := program width bits (if inserting then .insert else .move) v target
    let first := meaning p c records
    let firstSource := source (if inserting then .insert else .move) state v target
    have hf := program_correct bits (if inserting then .insert else .move) v target records state c hm hc hw hrow (hv v List.mem_cons_self) htarget
    have hl := ih first.records firstSource.value first.cursor hf.represented hf.closed (fun u hu => hv u (List.mem_cons_of_mem _ hu))
    simp only [batch,meaning_charge,meaning_bind]
    refine ⟨hl.represented,hl.closed,?_,?_,keeps_trans _ records first.records _ hf.outer hl.outer⟩
    · change first.words+(meaning (batch width bits inserting target rest) first.cursor first.records).words+64=
        firstSource.words+(batchSource inserting target rest firstSource.value).words+64
      rw [hf.words,hl.words]
    · change first.calls+(meaning (batch width bits inserting target rest) first.cursor first.records).calls=
        firstSource.requests+(batchSource inserting target rest firstSource.value).requests
      rw [hf.calls,hl.calls]

theorem batch_bounds (inserting : Bool) (target : Nat) (vs : List Nat) (state : IndexedCells.State Nat) :
    (batchSource inserting target vs state).words≤320*vs.length+64 ∧
    (batchSource inserting target vs state).requests≤11*vs.length := by
  induction vs generalizing state with
  | nil => change 64≤64 ∧ 0≤0;decide
  | cons v rest ih =>
    have hf := source_bounds (if inserting then .insert else .move) state v target
    have hl := ih (source (if inserting then .insert else .move) state v target).value
    simp only [batchSource,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end DynamicLexBFS.PaperMemberWordLoops
