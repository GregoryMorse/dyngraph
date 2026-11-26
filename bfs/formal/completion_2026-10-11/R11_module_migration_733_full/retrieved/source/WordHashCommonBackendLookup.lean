module
public import WordHashCommonBackendLookupControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookup
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCore (CoreRep fuel)
open WordHashCommonBackendLookupControl (Live round more next)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let checked:=round dataWidth base state
  if checked.1.2 then (checked.1.1,checked.2)
  else
    let returned:=profile dataWidth base checked.1.1
    (returned.1,checked.2+returned.2)
termination_by fuel dataWidth state.val
decreasing_by exact WordHashCommonBackendLookupControl.round_decreases dataWidth base state (by assumption)

def visits {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  if more physical then 1+visits base (WordHashPhysicalLoops.stepRaw base.val physical) else 1
termination_by (WordHashInteriorLookup.fuel physical.store).val
decreasing_by
  have hn:=WordHashCommonBackendLookupControl.more_nonzero physical (by assumption)
  rw [WordHashPhysicalLoops.step_fuel,WordHashLookupPacket.word_value dataWidth _
    (by have hv:=(WordHashInteriorLookup.fuel physical.store).isLt;omega)]
  omega

def factor : Nat := WordHashCommonROMNativeCall.allowance+79

theorem profile_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (profile dataWidth base state).1.val (WordHashPhysicalLoops.lookup base.val physical) ∧
    (profile dataWidth base state).2≤factor*visits base physical := by
  have hr:=WordHashCommonBackendLookupControl.round_refines dataWidth base state physical h
  rw [profile,WordHashCommonBackendLookupControl.physical_lookup_eq,visits]
  cases hm : more physical with
  | false =>
    have stopped : (round dataWidth base state).1.2=true := hr.2.1.trans (by rw [hm];rfl)
    simp only [stopped,ite_true,Bool.false_eq_true,ite_false,Nat.mul_one]
    exact ⟨by simpa only [next,hm,Bool.false_eq_true,ite_false] using hr.1,hr.2.2⟩
  | true =>
    have running : (round dataWidth base state).1.2=false := hr.2.1.trans (by rw [hm];rfl)
    have core : CoreRep dataWidth (round dataWidth base state).1.1.val (WordHashPhysicalLoops.stepRaw base.val physical) :=
      by simpa only [next,hm,ite_true] using hr.1
    have ih:=profile_refines dataWidth base (round dataWidth base state).1.1 _ core
    simp only [running,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨ih.1,?_⟩
    have hc:=hr.2.2
    have ht:=ih.2
    change (round dataWidth base state).2+(profile dataWidth base (round dataWidth base state).1.1).2≤factor*(1+visits base (WordHashPhysicalLoops.stepRaw base.val physical))
    rw [Nat.mul_add,Nat.mul_one]
    change (round dataWidth base state).2≤factor at hc
    omega
termination_by fuel dataWidth state.val
decreasing_by
  exact WordHashCommonBackendLookupControl.round_decreases dataWidth base state (by rw [running];decide)

theorem visits_positive {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    1≤visits base physical := by rw [visits];split <;> omega

theorem final_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth (profile dataWidth base state).1.val := (profile dataWidth base state).1.property

end DynamicLexBFS.WordHashCommonBackendLookup
