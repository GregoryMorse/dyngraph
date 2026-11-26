module
public import PaperChildWordCost

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Standard-model pricing of a fixed logical primitive trace. A law is
about ONE dictionary operation at each fixed logical request index, never
an algorithm, traversal or supplied total. The existing initialized dynamic
dictionary below supplies an instance, including resizing and retained-seed
layout dependence. Scalar work and request counts come from the pseudocode.
The price family cannot select requests using the seed or observed costs. -/
namespace DynamicLexBFS.PaperPrimitiveTime
open PaperVerifierMeter PaperHashBuckets PaperHashChain PaperAffineHash PaperHashSums

abbrev Price (width : Nat) := Nat → Seed width → Nat

def Law {width : Nat} (price : Price width) (C : Nat) : Prop :=
  ∀ index,mean (price index)≤C*samples width

def interval {width : Nat} (price : Price width) (offset count : Nat) (seed : Seed width) : Nat :=
  total count (fun index => price (offset+index) seed)

def charge {width : Nat} (price : Price width) (offset words requests : Nat) (seed : Seed width) : Nat :=
  words+interval price offset requests seed

theorem interval_mean {width : Nat} (price : Price width) (C : Nat) (law : Law price C) (offset count : Nat) :
    mean (fun seed => interval price offset count seed)≤C*count*samples width := by
  induction count with
  | zero => simp only [interval,total_zero,mean_constant,Nat.mul_zero,Nat.zero_mul];exact Nat.le_refl 0
  | succ count ih =>
    have same : (fun seed => interval price offset (count+1) seed)=
        (fun seed => interval price offset count seed+price (offset+count) seed) := by
      funext seed;exact total_succ count _
    rw [same,mean_add]
    exact Nat.le_trans (Nat.add_le_add ih (law (offset+count))) (by
      simp only [Nat.mul_succ,Nat.add_mul];exact Nat.le_refl _)

theorem charge_mean {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset words requests : Nat) :
    mean (fun seed => charge price offset words requests seed)≤C*(words+requests)*samples width := by
  have requestsMean := interval_mean price C law offset requests
  have scalar : words≤C*words := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right words positive
  have scalarMean := Nat.mul_le_mul_right (samples width) scalar
  simp only [charge,mean_add,mean_constant]
  rw [Nat.mul_comm (samples width) words,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add scalarMean requestsMean

theorem charge_join {width : Nat} (price : Price width) (offset leftWords leftRequests rightWords rightRequests : Nat)
    (seed : Seed width) :
    charge price offset (leftWords+rightWords) (leftRequests+rightRequests) seed=
      charge price offset leftWords leftRequests seed+
        charge price (offset+leftRequests) rightWords rightRequests seed := by
  simp only [charge,interval,total_split,Nat.add_assoc]
  omega

theorem interleave_law {width : Nat} {Bank : Type} (prices : Bank → Price width) (C : Nat)
    (laws : ∀ bank,Law (prices bank) C) (select : Nat → Bank × Nat) :
    Law (fun index seed => prices (select index).1 (select index).2 seed) C := by
  intro index;exact laws (select index).1 (select index).2

-- Prefixes name states in the existing one-pass dictionary execution. This
-- is a cost measurement, not a runtime procedure that replays every prefix.
def initializedPrice {width : Nat} (fresh : Table) (actions : List (Action width)) : Price width :=
  fun index seed => if h : index<actions.length then
    units (PaperChildWordProgram.execute seed (PaperLinearHistory.run seed fresh (actions.take index)).value actions[index])
  else 0

theorem initialized_law {width : Nat} (hw : 2≤width) (fresh : Table) (actions : List (Action width))
    (safe : PaperLinearHistory.Safe width [] actions) : Law (initializedPrice fresh actions) 131072 := by
  intro index
  by_cases present : index<actions.length
  · have prefixSafe : PaperLinearHistory.Safe width [] (actions.take index) :=
      (PaperDictionarySegment.safe_append [] (actions.take index) (actions.drop index)
        (by rw [List.take_append_drop];exact safe)).1
    let records := PaperHashHistory.finalRecords [] (actions.take index)
    let cursor := PaperLinearHistory.control ⟨0,0⟩ [] (actions.take index)
    let old := fun seed => (PaperLinearHistory.run seed fresh (actions.take index)).value
    have initialized := (PaperLinearHistory.initialized_correct_mean hw fresh (actions.take index) prefixSafe).1
    have room : records.length<2^(width-2) := PaperLinearHistory.safe_final [] (actions.take index) prefixSafe
    have bits : cursor.bits+2≤width := by
      have oldBits := PaperLinearDictionary.room_bits (sample width 0 0) (old (sample width 0 0)) records
        (initialized (sample width 0 0)).1 hw room
      rw [(initialized (sample width 0 0)).2] at oldBits
      exact oldBits
    have actual := PaperChildWordCost.execute_mean old cursor records actions[index]
      (fun seed => (initialized seed).1) (fun seed => (initialized seed).2) bits
    have same : initializedPrice fresh actions index=(fun seed =>
        units (PaperChildWordProgram.execute seed (PaperLinearHistory.run seed fresh (actions.take index)).value actions[index])) := by
      funext seed;simp only [initializedPrice,dite_eq_left present]
    rw [same]
    exact actual
  · have same : initializedPrice fresh actions index=(fun _ => 0) := by
      funext seed;simp only [initializedPrice,dite_eq_right present]
    rw [same,mean_constant,Nat.mul_zero]
    exact Nat.zero_le _

end DynamicLexBFS.PaperPrimitiveTime
