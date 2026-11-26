module
public import PaperStoredSearchAdvance
public import PaperWholeSpaceInstalled
public import PaperWholeSpaceSweep

@[expose] public section

/-! The stored search step with the installed release-aware clients. The
done handle follows the actual empty reply. The outgoing row and returned
pop registers drive refinement, and both dictionary calls return their
actual banks to the caller. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open PaperBankProgram

def popped (state : LeafMachine.State Nat) (source v time : Nat) : LeafMachine.State Nat :=
  let old := PaperStoredSearchPop.popped state source v time
  PaperStoredSearchPop.withBase old
    (PaperWholeSpaceInstalled.released old.base (PaperWholeSpaceOuterCallers.dropped state.base.partition))

def advanced (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) : LeafMachine.State Nat :=
  let next := popped state source v time
  let groups := NeighborGroups.groups next.base.partition.members.owner (succ v)
  PaperStoredSearchPop.withBase next (PaperWholeSpaceSweep.result groups v time next.base)

def pop (width bits next slot source v time : Nat) : Program width (Nat × Nat) :=
  charge 128 (bind (lift .certificate (PaperCellMapWord.read width bits source)) (fun target =>
    bind (lift .certificate (PaperWholeSpaceInstalled.pop width bits next slot source v time)) (fun regs =>
      bind (lift .certificate (PaperMemberWordEmpty.program width bits source)) (fun empty =>
        bind (lift .done (PaperFringeMean.put width bits v (CertificateLeafMap.poppedHandle (target.getD 0) next empty)))
          (fun _ => .halt regs 64)))))

def advance (width bits next slot source v time : Nat) (outgoing : PaperRowWordModel.Native) : Program width (Nat × Nat) :=
  charge 128 (bind (pop width bits next slot source v time) (fun regs =>
    bind (PaperStoredSearchRead.read width bits v .outgoing outgoing) (fun neighbors =>
      lift .certificate (PaperWholeSpaceSweep.refine width bits regs.1 regs.2 neighbors v time))))

end DynamicLexBFS.PaperWholeSpaceStoredStep
