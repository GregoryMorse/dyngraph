import WordHashCommonBackendOwnedFrame
-- Uncompiled register-snapshot example, NOT the update entry implementation.
-- Full recapture loses original edit operands; see the adjacent README.
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEntry
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendControlState (Rep)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.boot
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedFrame.bound

def reference {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalFrame.Outcome dataWidth :=
  WordHashPhysicalFrame.normalize (WordHashCommonBackendIncomingBuild.input physical).frame physical

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let entered:=WordHashCommonBackendOwnedCaller.boot dataWidth state
  let normalized:=WordHashCommonBackendOwnedFrame.run dataWidth .normalize entered.1
  let captured:=WordHashCommonBackendOwnedCaller.boot dataWidth normalized.1
  (captured.1,entered.2+normalized.2+captured.2)

def bound : Nat := 233+WordHashCommonBackendOwnedFrame.bound+233

theorem input_frame (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashCommonBackendIncomingBuild.input physical).frame=WordHashCommonBackendControlInit.frame physical := rfl

theorem output_frame (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashCommonBackendIncomingBuild.input (reference physical).core).frame=(reference physical).frame := rfl

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (run dataWidth state).1.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core) ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (WordHashCommonBackendIncomingBuild.input (reference physical).core) ∧
    (run dataWidth state).2≤bound := by
  have he:=WordHashCommonBackendOwnedCaller.boot_correct_cost dataWidth state physical h cache
  have hn:=WordHashCommonBackendOwnedFrame.run_correct_cost dataWidth .normalize
    (WordHashCommonBackendOwnedCaller.boot dataWidth state).1
    (WordHashCommonBackendIncomingBuild.input physical)
    (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)
    he.1 he.2.1 he.2.2.1
  have core:=hn.1.1
  rw [WordHashCommonBackendOwnedFrame.normalize_exact] at core
  have hr:=WordHashCommonBackendOwnedCaller.boot_correct_cost dataWidth
    (WordHashCommonBackendOwnedFrame.run dataWidth .normalize
      (WordHashCommonBackendOwnedCaller.boot dataWidth state).1).1
    (reference physical).core core hn.2.1
  exact ⟨hr.1,hr.2.1,hr.2.2.1,Nat.add_le_add (Nat.add_le_add he.2.2.2.2 hn.2.2.2) hr.2.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth state).1 := by
  have hp:=run_correct_cost dataWidth state physical h cache
  exact ⟨hp.2.1,WordHashCommonBackendIncomingBuild.input (reference physical).core,
    WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEntry
