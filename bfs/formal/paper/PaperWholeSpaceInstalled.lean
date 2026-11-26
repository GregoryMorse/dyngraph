module
public import PaperWholeSpaceOuterCallers

@[expose] public section

/-! The inherited certificate-machine sequence uses the release-aware
partition operations. Retained certificate, map and scalar updates have
their original clients and evaluation order. -/
namespace DynamicLexBFS.PaperWholeSpaceInstalled
open History PaperRequestProgram PaperRequestBind

def pop (width bits next slot source v time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCellMapWord.read width bits source) (fun found =>
    bind (PaperWholeSpaceOuterCallers.pop width bits) (fun _ =>
      bind (PaperMemberWordEmpty.program width bits source) (fun empty =>
        bind (PaperCertificateWord.certificatePop width bits next (found.getD 0) source v time empty) (fun fresh =>
          bind (PaperCellMapWord.pop width bits source next empty) (fun _ => .halt (fresh,slot) 0))))))

def split (width bits next slot source : Nat) (hits : List Nat) (pivot time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCellMapWord.read width bits source) (fun found =>
    bind (PaperWholeSpaceOuterCallers.split width bits source slot hits) (fun _ =>
      bind (PaperCertificateWord.fork width bits next (found.getD 0) (.hit pivot) time (.cell slot) (.cell source)) (fun fresh =>
        bind (PaperCellMapWord.hit width bits source slot next) (fun _ => .halt (fresh,slot+1) 0)))))

def released (state : CertificateMachine.State Nat) (slot : Option Nat) : CertificateMachine.State Nat :=
  PaperMachineWord.withPart state (PaperWholeSpaceOuterCallers.releasedState state.partition slot)

end DynamicLexBFS.PaperWholeSpaceInstalled
