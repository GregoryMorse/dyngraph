module
public import WordHashCommonBackendOwnedEraseUnlink
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProtectedUnlink
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

attribute [local irreducible] WordHashCommonBackendOwnedEraseUnlink.run
  WordHashCommonBackendOwnedStack.profile

theorem saved_meaning (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    meaning key input (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)=
      meaning key input physical := by
  cases key with
  | stored source => rfl
  | counter counter => rfl
  | current source =>
    cases source <;> cases again <;>
      simp only [meaning,WordHashCommonBackendOwnedStack.reference,WordHashCommonBackendPairGuard.meaning,
        WordHashPhysicalStack.snapshot,WordHashInteriorUnlinkCost.read,WordHashPhysicalErase.savedCode,
        WordHashInteriorEraseCost.saveCode,WordHashInteriorEraseCost.resaveCode,Bool.false_eq_true,ite_false,ite_true,WordHashPhysicalStack.run,
        WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]

def reference {dataWidth : Nat} (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let pushed:=WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical
  let removed:=WordHashCommonBackendOwnedEraseUnlink.reference base destination key input pushed
  WordHashCommonBackendOwnedStack.reference base WordHashInteriorUnlinkCost.popCode removed

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base again destination key input physical).core=
      WordHashPhysicalErase.protectedCall again base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        input.packet (meaning key input physical) physical.core := by
  change WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.popCode
    (WordHashCommonBackendOwnedEraseUnlink.reference base destination key input
      (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)).core=_
  rw [WordHashCommonBackendOwnedEraseUnlink.reference_core dataWidth base destination key stable input,
    saved_meaning]
  rfl

def charge {dataWidth : Nat} (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  224+WordHashCommonBackendOwnedEraseUnlink.charge base destination key input
    (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical)+224

def run (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile dataWidth base (WordHashPhysicalErase.savedCode again)
    (WordHashPhysicalErase.saved_only again) state
  let removed:=WordHashCommonBackendOwnedEraseUnlink.run dataWidth base destination key saved.1
    (WordHashCommonBackendOwnedStack.profile_ready dataWidth base (WordHashPhysicalErase.savedCode again)
      (WordHashPhysicalErase.saved_only again) state ready) hword
  let restored:=WordHashCommonBackendOwnedStack.profile dataWidth base WordHashInteriorUnlinkCost.popCode
    (by repeat' constructor) removed.1
  (restored.1,saved.2+removed.2+restored.2)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base again destination key state ready hword).1.current.control (reference base again destination key input physical) ∧
    Cache dataWidth (run dataWidth base again destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base again destination key state ready hword).1 input ∧
    (run dataWidth base again destination key state ready hword).1.current.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (run dataWidth base again destination key state ready hword).2≤charge base again destination key input physical := by
  let saved:=WordHashCommonBackendOwnedStack.profile dataWidth base (WordHashPhysicalErase.savedCode again)
    (WordHashPhysicalErase.saved_only again) state
  let savedReady:=WordHashCommonBackendOwnedStack.profile_ready dataWidth base (WordHashPhysicalErase.savedCode again)
    (WordHashPhysicalErase.saved_only again) state ready
  let removed:=WordHashCommonBackendOwnedEraseUnlink.run dataWidth base destination key saved.1 savedReady hword
  have hs:=WordHashCommonBackendOwnedStack.profile_correct_cost dataWidth base (WordHashPhysicalErase.savedCode again)
    (WordHashPhysicalErase.saved_only again) state input physical h cache owned
  have hu:=WordHashCommonBackendOwnedEraseUnlink.run_correct_cost dataWidth base destination key saved.1 savedReady hword
    input (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical) hs.1 hs.2.1 hs.2.2.1
  have hp:=WordHashCommonBackendOwnedStack.profile_correct_cost dataWidth base WordHashInteriorUnlinkCost.popCode
    (by repeat' constructor) removed.1 input _ hu.1 hu.2.1 hu.2.2.1
  have hsBound : saved.2≤224 := by cases again <;> exact hs.2.2.2
  have hpBound : (WordHashCommonBackendOwnedStack.profile dataWidth base WordHashInteriorUnlinkCost.popCode
    (by repeat' constructor) removed.1).2≤224 := hp.2.2.2
  exact ⟨hp.1,hp.2.1,hp.2.2.1,
    (WordHashCommonBackendOwnedStack.profile_depth dataWidth base WordHashInteriorUnlinkCost.popCode
      (by repeat' constructor) removed.1).trans hu.2.2.2.1,
    Nat.add_le_add (Nat.add_le_add hsBound hu.2.2.2.2) hpBound⟩

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base again destination key state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base again destination key state ⟨cache,input,physical,h,owned⟩ hword
    input physical h cache owned
  exact ⟨hp.2.1,input,reference base again destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedProtectedUnlink
