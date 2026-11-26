module
public import WordHashCommonBackendUnlinkControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkDescent
open WordHashLookupPacket (Word word)
open WordHashCommonBackendUnlinkControl (Live round increment)
open WordHashCommonBackendCore (fuel)
open WordHashCommonBackendDepth (Rep)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let checked:=round dataWidth base state
  if checked.1.2 then checked.1.1 else run dataWidth base (increment dataWidth checked.1.1).1
termination_by fuel dataWidth state.val.backend
decreasing_by
  rw [WordHashCommonBackendUnlinkControl.increment_fuel]
  exact WordHashCommonBackendUnlinkControl.round_decreases dataWidth base state (by assumption)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let checked:=round dataWidth base state
  if checked.1.2 then (checked.1.1,checked.2)
  else
    let bumped:=increment dataWidth checked.1.1
    let returned:=profile dataWidth base bumped.1
    (returned.1,checked.2+bumped.2+returned.2)
termination_by fuel dataWidth state.val.backend
decreasing_by
  rw [WordHashCommonBackendUnlinkControl.increment_fuel]
  exact WordHashCommonBackendUnlinkControl.round_decreases dataWidth base state (by assumption)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=(profile dataWidth base state).1 := by
  rw [run,profile]
  split
  · rfl
  · exact run_eq_profile dataWidth base (increment dataWidth (round dataWidth base state).1.1).1
termination_by fuel dataWidth state.val.backend
decreasing_by
  rw [WordHashCommonBackendUnlinkControl.increment_fuel]
  exact WordHashCommonBackendUnlinkControl.round_decreases dataWidth base state (by assumption)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (run dataWidth base state).val
      (WordHashUnlinkMachine.descend base.val depth physical).1
      (WordHashUnlinkMachine.descend base.val depth physical).2 := by
  have hr:=WordHashCommonBackendUnlinkControl.round_refines dataWidth base state physical depth h
  rw [run,WordHashUnlinkMachine.descend]
  cases ha : WordHashUnlinkMachine.advance base.val physical with
  | halt result =>
    rw [ha] at hr
    simp only [hr.1.2,ite_true]
    exact hr.1.1
  | more result =>
    rw [ha] at hr
    have hn:=WordHashCommonBackendUnlinkControl.increment_refines dataWidth (round dataWidth base state).1.1 result depth hr.1.1
    have ih:=run_refines dataWidth base (increment dataWidth (round dataWidth base state).1.1).1 result (word dataWidth (depth.val+1)) hn
    simp only [hr.1.2,Bool.false_eq_true,ite_false]
    exact ih
termination_by fuel dataWidth state.val.backend
decreasing_by
  rw [WordHashCommonBackendUnlinkControl.increment_fuel]
  have selected:=(WordHashCommonBackendUnlinkControl.round_refines dataWidth base state physical depth h).1
  rw [ha] at selected
  exact WordHashCommonBackendUnlinkControl.round_decreases dataWidth base state (by rw [selected.2];decide)

def factor : Nat := 2*WordHashCommonROMNativeCall.allowance+334

theorem profile_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    (profile dataWidth base state).2≤factor*WordHashUnlinkMachine.visits base.val physical := by
  have hr:=WordHashCommonBackendUnlinkControl.round_refines dataWidth base state physical depth h
  rw [profile,WordHashUnlinkMachine.visits]
  cases ha : WordHashUnlinkMachine.advance base.val physical with
  | halt result =>
    rw [ha] at hr
    simp only [hr.1.2,ite_true,Nat.mul_one]
    unfold factor
    omega
  | more result =>
    rw [ha] at hr
    have hn:=WordHashCommonBackendUnlinkControl.increment_refines dataWidth (round dataWidth base state).1.1 result depth hr.1.1
    have ih:=profile_bound dataWidth base (increment dataWidth (round dataWidth base state).1.1).1 result (word dataWidth (depth.val+1)) hn
    simp only [hr.1.2,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add,Nat.mul_one]
    have hc:=WordHashCommonBackendUnlinkControl.increment_count dataWidth (round dataWidth base state).1.1
    have hs : (round dataWidth base state).2+6≤factor := by unfold factor;omega
    omega
termination_by fuel dataWidth state.val.backend
decreasing_by
  rw [WordHashCommonBackendUnlinkControl.increment_fuel]
  have selected:=(WordHashCommonBackendUnlinkControl.round_refines dataWidth base state physical depth h).1
  rw [ha] at selected
  exact WordHashCommonBackendUnlinkControl.round_decreases dataWidth base state (by rw [selected.2];decide)

end DynamicLexBFS.WordHashCommonBackendUnlinkDescent
