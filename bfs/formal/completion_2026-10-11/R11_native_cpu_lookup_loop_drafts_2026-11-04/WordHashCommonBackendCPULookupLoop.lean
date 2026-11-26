module
public import WordHashCommonBackendCPUFuelLoop
public import WordHashCommonBackendCPUFuelLoopRefinement

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULookupLoop
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live round fuel)
open WordHashCommonBackendLookupControl (more next)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendCPUFuelLoop.run (round dataWidth base) (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendCPULookupRound.round_decreases dataWidth base current continuing) state

def factor : Nat := WordHashCommonROMNativeCall.allowance+678

theorem profile_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      (profile dataWidth base state).2≤factor*WordHashCommonBackendLookup.visits base reference := by
  let relation : Live dataWidth → WordHashPhysicalStack.State dataWidth → Prop := fun current target=>
    ∃ view, Rep dataWidth current.val.core.memory view ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target ∧ Cache dataWidth (backend dataWidth view)
  have one (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth) (related : relation current target) :
      relation (round dataWidth base current).1.1 (if more target then WordHashPhysicalLoops.stepRaw base.val target else target) ∧
      (round dataWidth base current).1.2= !more target ∧ (round dataWidth base current).2≤factor := by
    obtain ⟨view,bank,core,cached⟩:=related
    have checked:=WordHashCommonBackendCPULookupRound.ready dataWidth base current.val view target bank core cached
    exact ⟨⟨WordHashCommonBackendCPULookupRound.after dataWidth base current.val view,checked.1,checked.2.1,checked.2.2.1⟩,
      checked.2.2.2.1,checked.2.2.2.2⟩
  have counts (target : WordHashPhysicalStack.State dataWidth) : WordHashCommonBackendLookup.visits base target=
      if more target then 1+WordHashCommonBackendLookup.visits base (WordHashPhysicalLoops.stepRaw base.val target) else 1 := by
    rw [WordHashCommonBackendLookup.visits]
  have actual:=WordHashCommonBackendCPUFuelLoopRefinement.refines (round dataWidth base) (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendCPULookupRound.round_decreases dataWidth base current continuing)
    more (WordHashPhysicalLoops.stepRaw base.val) (WordHashPhysicalLoops.lookup base.val)
    (WordHashCommonBackendLookup.visits base) relation factor one
    (WordHashCommonBackendLookupControl.physical_lookup_eq dataWidth base) counts state reference
    ⟨logical,represented,original,cache⟩
  obtain ⟨following,bank,core,cached⟩:=actual.1
  exact ⟨following,bank,core,cached,actual.2⟩

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (profile dataWidth base state).1.val.core.memory
      (WordHashPhysicalLoops.lookup base.val reference) ∧
    (profile dataWidth base state).2≤factor*WordHashCommonBackendLookup.visits base reference := by
  obtain ⟨following,bank,core,_,bound⟩:=profile_refines dataWidth base state logical reference represented original cache
  exact ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core,bound⟩

theorem visits_le_fuel (dataWidth : Nat) (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendLookup.visits base reference≤(WordHashInteriorLookup.fuel reference.store).val+1 := by
  rw [WordHashCommonBackendLookup.visits]
  split
  · rename_i running
    have positive:=WordHashCommonBackendLookupControl.more_nonzero reference running
    have returned:=visits_le_fuel dataWidth base (WordHashPhysicalLoops.stepRaw base.val reference)
    rw [WordHashPhysicalLoops.step_fuel,WordHashLookupPacket.word_value dataWidth _
      (by have bounded:=(WordHashInteriorLookup.fuel reference.store).isLt;omega)] at returned
    omega
  · omega
termination_by (WordHashInteriorLookup.fuel reference.store).val
decreasing_by
  have positive:=WordHashCommonBackendLookupControl.more_nonzero reference (by assumption)
  rw [WordHashPhysicalLoops.step_fuel,WordHashLookupPacket.word_value dataWidth _
    (by have bounded:=(WordHashInteriorLookup.fuel reference.store).isLt;omega)]
  exact Nat.sub_lt (Nat.pos_of_ne_zero positive) (by decide)

theorem installed_reference (dataWidth : Nat) (base : Word dataWidth)
    (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    let live : Live dataWidth:=⟨initial,logical,reference,WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical,original,cache⟩
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (profile dataWidth base live).1.val.core.memory
      (WordHashPhysicalLoops.lookup base.val reference) ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (profile dataWidth base live).2≤85+factor*WordHashCommonBackendLookup.visits base reference := by
  let initial:={hardware with core:={hardware.core with memory:=
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
  let live : Live dataWidth:=⟨initial,logical,reference,WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical,original,cache⟩
  have actual:=stored_reference dataWidth base live logical reference
    (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical) original cache
  refine ⟨actual.1,?_⟩
  change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
    (profile dataWidth base live).2≤85+factor*WordHashCommonBackendLookup.visits base reference
  rw [WordHashCommonBackendCPUStorage.install_count]
  exact Nat.add_le_add_left actual.2 85

end DynamicLexBFS.WordHashCommonBackendCPULookupLoop
