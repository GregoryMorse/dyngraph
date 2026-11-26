import WordHashCommonBackendUnwindControl
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkUnwind
open WordHashLookupPacket (Word word)
open WordHashCommonBackendUnlinkControl (Live)
open WordHashCommonBackendUnwindControl (test down resume)
open WordHashCommonBackendDepth (Rep)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let checked:=test dataWidth state
  if checked.1.2 then checked.1.1
  else run dataWidth base (resume dataWidth base (down dataWidth checked.1.1).1).1
termination_by state.val.depth.val
decreasing_by exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state (by assumption)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let checked:=test dataWidth state
  if checked.1.2 then (checked.1.1,checked.2)
  else
    let bumped:=down dataWidth checked.1.1
    let resumed:=resume dataWidth base bumped.1
    let returned:=profile dataWidth base resumed.1
    (returned.1,checked.2+bumped.2+resumed.2+returned.2)
termination_by state.val.depth.val
decreasing_by exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state (by assumption)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=(profile dataWidth base state).1 := by
  rw [run,profile]
  split
  · rfl
  · exact run_eq_profile dataWidth base (resume dataWidth base (down dataWidth (test dataWidth state).1.1).1).1
termination_by state.val.depth.val
decreasing_by exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state (by assumption)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (run dataWidth base state).val (WordHashUnlinkMachine.unwind base.val depth physical) (word dataWidth 0) := by
  have ht:=WordHashCommonBackendUnwindControl.test_refines dataWidth state physical depth h
  rw [run,WordHashUnlinkMachine.unwind]
  by_cases hz : depth.val=0
  · have stopped : (test dataWidth state).1.2=true := by rw [ht.2];exact decide_eq_true hz
    simp only [stopped,ite_true,hz,dite_true]
    have zero : word dataWidth 0=depth := by
      apply Fin.ext
      rw [WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _),hz]
    rw [zero]
    exact ht.1
  · have continuing : (test dataWidth state).1.2=false := by rw [ht.2];exact decide_eq_false hz
    have hd:=WordHashCommonBackendUnwindControl.down_refines dataWidth (test dataWidth state).1.1 physical depth ht.1
    have hr:=WordHashCommonBackendUnwindControl.resume_refines dataWidth base (down dataWidth (test dataWidth state).1.1).1 physical (word dataWidth (depth.val-1)) hd
    have ih:=run_refines dataWidth base (resume dataWidth base (down dataWidth (test dataWidth state).1.1).1).1
      (WordHashUnlinkMachine.resume base.val physical) (word dataWidth (depth.val-1)) hr
    simp only [continuing,Bool.false_eq_true,ite_false,hz,dite_false]
    exact ih
termination_by state.val.depth.val
decreasing_by exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state (by rw [continuing];decide)

def factor : Nat := WordHashCommonROMNativeCall.allowance+865

theorem profile_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    (profile dataWidth base state).2≤factor*(depth.val+1) := by
  have ht:=WordHashCommonBackendUnwindControl.test_refines dataWidth state physical depth h
  rw [profile]
  by_cases hz : depth.val=0
  · have stopped : (test dataWidth state).1.2=true := by rw [ht.2];exact decide_eq_true hz
    simp only [stopped,ite_true,hz,Nat.zero_add,Nat.mul_one]
    rw [WordHashCommonBackendUnwindControl.test_count]
    unfold factor
    omega
  · have continuing : (test dataWidth state).1.2=false := by rw [ht.2];exact decide_eq_false hz
    have hd:=WordHashCommonBackendUnwindControl.down_refines dataWidth (test dataWidth state).1.1 physical depth ht.1
    have hr:=WordHashCommonBackendUnwindControl.resume_refines dataWidth base (down dataWidth (test dataWidth state).1.1).1 physical (word dataWidth (depth.val-1)) hd
    have ih:=profile_bound dataWidth base (resume dataWidth base (down dataWidth (test dataWidth state).1.1).1).1
      (WordHashUnlinkMachine.resume base.val physical) (word dataWidth (depth.val-1)) hr
    have hv : (word dataWidth (depth.val-1)).val+1=depth.val := by
      rw [WordHashLookupPacket.word_value _ _ (by have hf:=depth.isLt;omega)]
      omega
    rw [hv] at ih
    simp only [continuing,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add,Nat.mul_one]
    have hc:=WordHashCommonBackendUnwindControl.test_count dataWidth state
    have hb:=WordHashCommonBackendUnwindControl.down_count dataWidth (test dataWidth state).1.1
    have hs:=WordHashCommonBackendUnwindControl.resume_count dataWidth base (down dataWidth (test dataWidth state).1.1).1
    have step : (test dataWidth state).2+(down dataWidth (test dataWidth state).1.1).2+
        (resume dataWidth base (down dataWidth (test dataWidth state).1.1).1).2≤factor := by unfold factor;omega
    omega
termination_by state.val.depth.val
decreasing_by exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state (by rw [continuing];decide)

end DynamicLexBFS.WordHashCommonBackendUnlinkUnwind
