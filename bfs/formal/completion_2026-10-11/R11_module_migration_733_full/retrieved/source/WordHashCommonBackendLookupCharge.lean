module
public import WordHashCommonBackendLookup
public import WordHashPhysicalLoopCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookupCharge
open WordHashLookupPacket (Word word)
open WordHashCommonBackendLookup (visits factor profile)
open WordHashCommonBackendLookupControl (more Live)
open WordHashCommonBackendCore (CoreRep)

theorem visits_eq (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    visits base physical=WordHashPhysicalLoopCost.lookupVisits base.val physical+1 := by
  generalize hn : (WordHashInteriorLookup.fuel physical.store).val=n
  induction n using Nat.strongRecOn generalizing physical with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel physical.store).val=0
    · rw [visits,WordHashPhysicalLoopCost.lookupVisits]
      simp only [more,hz,ite_true,dite_true,Bool.false_eq_true,ite_false,Nat.zero_add]
    · have hd : (WordHashInteriorLookup.fuel (WordHashPhysicalLoops.stepRaw base.val physical).store).val<
          (WordHashInteriorLookup.fuel physical.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,WordHashLookupPacket.word_value dataWidth _
          (by have hf:=(WordHashInteriorLookup.fuel physical.store).isLt;omega)]
        omega
      have ht:=ih _ hd (WordHashPhysicalLoops.stepRaw base.val physical) rfl
      rw [visits,WordHashPhysicalLoopCost.lookupVisits]
      simp only [more,hz,ite_false,dite_false]
      split <;> omega

theorem reference_visits_bound (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    visits base physical≤(WordHashInteriorLookup.profile physical.store).2 := by
  rw [visits_eq]
  exact WordHashPhysicalLoopCost.lookup_reference_work base.val physical

theorem profile_reference_charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (profile dataWidth base state).1.val (WordHashPhysicalLoops.lookup base.val physical) ∧
    (profile dataWidth base state).2≤factor*(WordHashInteriorLookup.profile physical.store).2 := by
  have hr:=WordHashCommonBackendLookup.profile_refines dataWidth base state physical h
  exact ⟨hr.1,Nat.le_trans hr.2 (Nat.mul_le_mul_left factor (reference_visits_bound dataWidth base physical))⟩

end DynamicLexBFS.WordHashCommonBackendLookupCharge
