module
public import PaperWholeSpaceInstalled
public import PaperRefineWord

@[expose] public section

/-! The original grouped neighbor pass with release at actual detachments.
Only the installed split and returned scalar registers drive the loop. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep
open PaperRequestProgram PaperRequestBind

def step (state : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat) :
    CertificateMachine.State Nat :=
  let raw := PaperRecordingStep.machineSplit state source hits pivot time
  let detach := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
  PaperWholeSpaceInstalled.released raw.value (if detach then some source else none)

def result : List (Nat × List Nat) → Nat → Nat → CertificateMachine.State Nat → CertificateMachine.State Nat
  | [], _, _, state => state
  | (source,hits) :: rest, pivot, time, state => result rest pivot time (step state source hits pivot time)

def loop (width bits : Nat) : List (Nat × List Nat) → Nat → Nat → Nat → Nat → Program width (Nat × Nat)
  | [], _, _, next, slot => .halt (next,slot) 64
  | (source,hits) :: rest, pivot, time, next, slot =>
    charge 64 (bind (PaperWholeSpaceInstalled.split width bits next slot source hits pivot time) (fun regs =>
      loop width bits rest pivot time regs.1 regs.2))

def refine (width bits next slot : Nat) (neighbors : List Nat) (pivot time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperGroupingCollect.collect width bits neighbors) (fun input =>
    bind (PaperGroupingWord.group width bits input) (fun groups =>
      loop width bits groups pivot time next slot)))

end DynamicLexBFS.PaperWholeSpaceSweep
