module
public import PaperActiveJoinMean

@[expose] public section

set_option maxRecDepth 2048

/-! D2 / LEX:thm:complexity and LEX:lem:aux: compute the deletion stream
from actual live-partition and position replies. Scratch initialization and
reverse collection are paid RAM loops. No deletion list is an execution input. -/
namespace DynamicLexBFS.PaperCleanupBucketsMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter

def fill (width bits T : Nat) : List Nat → RankStore.Store Nat → Program width (RankStore.Store Nat)
  | [],state => .halt state 64
  | v::vs,state => charge 64 (bind (PaperPrefixScanWord.read width bits v) (fun found =>
      fill width bits T vs (match found with
        | none => state
        | some i => RankStore.put state (i-T-1) (some v))))

theorem fill_meaning {width : Nat} (bits T : Nat) (xs : List Nat) (state : RankStore.Store Nat)
    (position : PositionStore.Store Nat) (records : List Entry) (c : Cursor)
    (hm : PaperPositionWordModel.Rep bits records position) (hw : 2*bits+2≤width)
    (hx : ∀ v,v∈xs → v<2^bits) :
    let out := meaning (fill width bits T xs state) c records
    out.answer=(PaperBucketProgram.fill position T xs state).value ∧ out.records=records ∧
      out.words=128*xs.length+64 ∧ out.calls=xs.length := by
  induction xs generalizing state c with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    have first := PaperPrefixScanWord.read_correct bits v records position c hm hw (hx v List.mem_cons_self)
    cases found : position v with
    | none =>
      have tail := ih (state:=state) (c:=PaperLinearPolicy.choose c records.length)
        (fun u hu => hx u (List.mem_cons_of_mem _ hu))
      simp only [fill,meaning_charge,meaning_bind,first,found,PaperBucketProgram.fill,Option.map_none]
      exact ⟨tail.1,tail.2.1,by have h:=tail.2.2.1;simp only [List.length_cons];omega,
        by have h:=tail.2.2.2;simp only [List.length_cons];omega⟩
    | some i =>
      have tail := ih (state:=RankStore.put state (i-T-1) (some v)) (c:=PaperLinearPolicy.choose c records.length)
        (fun u hu => hx u (List.mem_cons_of_mem _ hu))
      simp only [fill,meaning_charge,meaning_bind,first,found,PaperBucketProgram.fill,Option.map_some]
      exact ⟨tail.1,tail.2.1,by have h:=tail.2.2.1;simp only [List.length_cons];omega,
        by have h:=tail.2.2.2;simp only [List.length_cons];omega⟩

theorem collect_work (state : RankStore.Store Nat) (n : Nat) :
    units (PaperBucketProgram.collect state n)=64*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hv : state n <;> simp only [PaperBucketProgram.collect,hv,units] at * <;> omega

def build {width : Nat} (bits T n : Nat) (xs : List Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperLinearDictionary.State) : Result (List Nat × PaperLinearDictionary.State) :=
  let empty := PaperOuterModel.rankClear (fun _ => none) 0 n
  let filled := run seed (fill width bits T xs empty.value) old
  let collected := PaperBucketProgram.collect filled.value.1 n
  ⟨(collected.value,filled.value.2),units empty+units filled+units collected+128,0⟩

theorem build_correct_mean {width : Nat} (bits T n : Nat) (xs : List Nat)
    (position : PositionStore.Store Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hold : ∀ seed,PaperLinearDictionary.Model seed (old seed) records)
    (control : ∀ seed,(old seed).cursor=c)
    (hm : PaperPositionWordModel.Rep bits records position) (hw : 2*bits+2≤width)
    (hx : ∀ v,v∈xs → v<2^bits) (room : records.length+xs.length<2^(width-2)) :
    let empty := PaperOuterModel.rankClear (fun _ => none) 0 n
    let spec := meaning (fill width bits T xs empty.value) c records
    (∀ seed,PaperLinearDictionary.Model seed (build bits T n xs seed (old seed)).value.2 records ∧
      (build bits T n xs seed (old seed)).value.2.cursor=spec.cursor ∧
      (build bits T n xs seed (old seed)).value.1=(PaperBucketProgram.build position T xs n).value) ∧
    PaperAffineHash.mean (fun seed => units (build bits T n xs seed (old seed)))≤
      1048576*(xs.length+n+1)*PaperAffineHash.samples width := by
  let empty : Result (RankStore.Store Nat) := PaperOuterModel.rankClear (fun _ => none) 0 n
  let filled := fun seed => run seed (fill width bits T xs empty.value) (old seed)
  let spec := meaning (fill width bits T xs empty.value) c records
  have view := fill_meaning bits T xs empty.value position records c hm hw hx
  have executed := PaperRequestMean.correct_mean (by omega : 2≤width) (fill width bits T xs empty.value)
    old c records hold control (by rw [view.2.2.2];exact room)
  have answer : ∀ seed,(filled seed).value.1=(PaperBucketProgram.fill position T xs empty.value).value :=
    fun seed => (executed.1 seed).2.1.trans view.1
  refine ⟨?_,?_⟩
  · intro seed
    refine ⟨?_,(executed.1 seed).2.2,?_⟩
    · rw [←view.2.1];exact (executed.1 seed).1
    · change (PaperBucketProgram.collect (filled seed).value.1 n).value=_
      rw [answer seed]
      rfl
  · have emptyWork : units empty=12*n+8 := PaperRankOps.clear_words (fun _ => none) 0 n
    have cost : (fun seed => units (build bits T n xs seed (old seed)))=
        (fun seed => units empty+units (filled seed)+64*(n+1)+128) := by
      funext seed
      change units empty+units (filled seed)+units (PaperBucketProgram.collect (filled seed).value.1 n)+128+0=_
      rw [Nat.add_zero,collect_work]
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
      PaperAffineHash.mean_constant,PaperAffineHash.mean_constant,PaperAffineHash.mean_constant]
    have scalar : spec.words+262144*(spec.calls+1)≤524288*(xs.length+1) := by
      have a : spec.words=128*xs.length+64 := view.2.2.1
      have b : spec.calls=xs.length := view.2.2.2
      omega
    have meanF := Nat.le_trans executed.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar)
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) meanF) _) _)
    rw [emptyWork]
    rw [Nat.mul_comm (PaperAffineHash.samples width) (12*n+8),
      Nat.mul_comm (PaperAffineHash.samples width) (64*(n+1)),Nat.mul_comm (PaperAffineHash.samples width) 128,
      ←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end DynamicLexBFS.PaperCleanupBucketsMean
