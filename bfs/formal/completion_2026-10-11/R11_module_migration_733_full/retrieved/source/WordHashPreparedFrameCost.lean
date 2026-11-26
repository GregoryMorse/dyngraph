module
public import WordHashPreparedScheduleCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedFrameCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)
open WordHashWordProgram (Context)

attribute [local irreducible] WordHashCallerIngress.charged WordHashPreparedMutationCost.callerProfile

def ingressProfile {width : Nat} (input : WordHashCallerIngress.Input width)
    (code : List WordHashCallerIngress.Instruction) (state : State width) : State width × Nat :=
  let out:=WordHashCallerIngress.charged input code state.store
  ({state with store:=out.1},out.2+4)

theorem ingress_erasure {width : Nat} (input : WordHashCallerIngress.Input width)
    (code : List WordHashCallerIngress.Instruction) (state : State width) :
    (ingressProfile input code state).1=WordHashPhysicalCaller.ingress input code state := by
  simp only [ingressProfile,WordHashPhysicalCaller.ingress,←WordHashCallerIngress.run_erasure]

theorem ingress_work {width : Nat} (input : WordHashCallerIngress.Input width)
    (code : List WordHashCallerIngress.Instruction) (state : State width) :
    (ingressProfile input code state).2=3*code.length+5 := by
  change (WordHashCallerIngress.charged input code state.store).2+4=_
  rw [WordHashCallerIngress.work]

def budget (code : WordHashResidentIR.Code) : Nat :=
  3*WordHashInteriorFrame.loadCode.length+WordHashPreparedMutationCost.callerAllowance (WordHashCallerIR.lift code)+32

def allowance : Nat := budget WordHashResidentLifecycle.normalizeCode+
  budget (WordHashResidentLifecycle.counterCode false)+budget WordHashABIResidentCore.dualCode+128

theorem allowance_bounds : budget WordHashResidentLifecycle.normalizeCode≤allowance ∧
    budget (WordHashResidentLifecycle.counterCode false)+32≤allowance ∧
    budget WordHashABIResidentCore.dualCode+budget WordHashResidentLifecycle.normalizeCode+16≤allowance := by
  unfold allowance;omega

def rawProfile {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : State width) : WordHashPhysicalFrame.Outcome width × Nat :=
  let loaded:=ingressProfile (WordHashInteriorFrame.source frame context state.store) WordHashInteriorFrame.loadCode state
  let changed:=WordHashPreparedMutationCost.callerProfile (WordHashCallerIR.lift code) loaded.1
  (⟨changed.1,(WordHashFlatABI.view changed.1.store).frame⟩,loaded.2+changed.2+8)

theorem raw_erasure {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : State width) :
    (rawProfile context code frame state).1=WordHashPhysicalFrame.raw context code frame state := by
  simp only [rawProfile,WordHashPhysicalFrame.raw,WordHashPhysicalFrame.load,
    ingress_erasure,WordHashPreparedMutationCost.caller_erasure]

theorem raw_work {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : State width) : (rawProfile context code frame state).2≤budget code := by
  let loaded:=ingressProfile (WordHashInteriorFrame.source frame context state.store) WordHashInteriorFrame.loadCode state
  have hi:=ingress_work (WordHashInteriorFrame.source frame context state.store) WordHashInteriorFrame.loadCode state
  have hc:=WordHashPreparedMutationCost.caller_work (WordHashCallerIR.lift code) loaded.1
  change loaded.2+(WordHashPreparedMutationCost.callerProfile (WordHashCallerIR.lift code) loaded.1).2+8≤_
  change loaded.2=_ at hi
  unfold budget;omega

def normalizeProfile {width : Nat} (frame : Frame width) (state : State width) :=
  rawProfile (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame state
def singleProfile {width : Nat} (frame : Frame width) (heads lives : Word width) (state : State width) :=
  rawProfile (⟨heads,lives,word width 0,word width 0⟩ : Context width) (WordHashResidentLifecycle.counterCode false) frame state
def dualProfile {width : Nat} (frame : Frame width) (oldHead oldCount newHead newCount : Word width) (state : State width) :=
  rawProfile (⟨oldHead,oldCount,newHead,newCount⟩ : Context width) WordHashABIResidentCore.dualCode frame state

theorem normalize_erasure {width : Nat} (frame : Frame width) (state : State width) :
    (normalizeProfile frame state).1=WordHashPhysicalFrame.normalize frame state := raw_erasure _ _ _ _
theorem single_erasure {width : Nat} (frame : Frame width) (heads lives : Word width) (state : State width) :
    (singleProfile frame heads lives state).1=WordHashPhysicalFrame.single frame heads lives state := raw_erasure _ _ _ _
theorem dual_erasure {width : Nat} (frame : Frame width) (oldHead oldCount newHead newCount : Word width) (state : State width) :
    (dualProfile frame oldHead oldCount newHead newCount state).1=WordHashPhysicalFrame.dual frame oldHead oldCount newHead newCount state := raw_erasure _ _ _ _

theorem normalize_work {width : Nat} (frame : Frame width) (state : State width) :
    (normalizeProfile frame state).2≤budget WordHashResidentLifecycle.normalizeCode := raw_work _ _ _ _
theorem single_work {width : Nat} (frame : Frame width) (heads lives : Word width) (state : State width) :
    (singleProfile frame heads lives state).2≤budget (WordHashResidentLifecycle.counterCode false) := raw_work _ _ _ _
theorem dual_work {width : Nat} (frame : Frame width) (oldHead oldCount newHead newCount : Word width) (state : State width) :
    (dualProfile frame oldHead oldCount newHead newCount state).2≤budget WordHashABIResidentCore.dualCode := raw_work _ _ _ _

end DynamicLexBFS.WordHashPreparedFrameCost
