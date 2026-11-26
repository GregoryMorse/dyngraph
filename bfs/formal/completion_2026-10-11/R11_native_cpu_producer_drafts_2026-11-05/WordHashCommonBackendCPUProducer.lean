module
public import WordHashCommonBackendCPUOptionBind
public import WordHashCommonBackendOwnedProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProducer
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashResidentProducer (Made)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUSelector.run WordHashCommonBackendCPUCandidate.run
  WordHashCommonBackendCPUOptionBind.run WordHashCommonBackendCPUOptionBind.cost

def selected (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUSelector.run dataWidth base state valid

def run (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Option (Made dataWidth) :=
  WordHashCommonBackendCPUOptionBind.run (selected dataWidth base state valid)
    (fun bits=>WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1
      (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))

def charge (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUOptionBind.cost (WordHashCommonBackendCPUSelector.charge dataWidth base state valid) (selected dataWidth base state valid)
    (fun bits=>WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw (selected dataWidth base state valid).1
      (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))

def bound : Nat := WordHashCommonBackendCPUSelector.bound+WordHashCommonBackendCPUCandidate.bound

theorem correct_cost (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base raw state valid).1 input (WordHashCommonBackendOwnedProducer.reference base raw input physical).1 ∧
      (run dataWidth base raw state valid).2=(WordHashCommonBackendOwnedProducer.reference base raw input physical).2 ∧ charge dataWidth base raw state valid≤bound := by
  have selection:=WordHashCommonBackendCPUSelector.correct_cost dataWidth base state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=selection.1
  have candidate : ∀ bits,Result dataWidth
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1
        (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)).1 input
      (WordHashCommonBackendOwnedCandidate.reference base bits raw (WordHashCommonBackendOwnedSelector.reference base input physical).1).1 ∧
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1
        (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)).2=
      (WordHashCommonBackendOwnedCandidate.reference base bits raw (WordHashCommonBackendOwnedSelector.reference base input physical).1).2 ∧
      WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw (selected dataWidth base state valid).1
        (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)≤WordHashCommonBackendCPUCandidate.bound := by
    intro bits
    exact WordHashCommonBackendCPUCandidate.correct_cost dataWidth base bits raw (selected dataWidth base state valid).1
      (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid) middle input
      (WordHashCommonBackendOwnedSelector.reference base input physical).1 b c k o hword
  let post : Live dataWidth→Option (Made dataWidth)→Prop:=fun state output=>
    Result dataWidth state input (WordHashCommonBackendOwnedProducer.reference base raw input physical).1 ∧
      output=(WordHashCommonBackendOwnedProducer.reference base raw input physical).2
  have noneCase : (selected dataWidth base state valid).2=none→post (selected dataWidth base state valid).1 none := by
    intro chosen
    have choice:=(selection.2.1.symm.trans chosen)
    have same : WordHashCommonBackendOwnedProducer.reference base raw input physical=((WordHashCommonBackendOwnedSelector.reference base input physical).1,none) := by
      unfold WordHashCommonBackendOwnedProducer.reference
      dsimp only
      rw [choice]
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨selection.1,rfl⟩
  have someCase : ∀ bits,(selected dataWidth base state valid).2=some bits→
      post (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1
        (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)).1
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1
        (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)).2 := by
    intro bits chosen
    have choice:=(selection.2.1.symm.trans chosen)
    have same : WordHashCommonBackendOwnedProducer.reference base raw input physical=
        WordHashCommonBackendOwnedCandidate.reference base bits raw (WordHashCommonBackendOwnedSelector.reference base input physical).1 := by
      unfold WordHashCommonBackendOwnedProducer.reference
      dsimp only
      rw [choice]
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨(candidate bits).1,(candidate bits).2.1⟩
  have result:=WordHashCommonBackendCPUOptionBind.correct_cost (selected dataWidth base state valid)
    (fun bits=>WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1 (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))
    post (WordHashCommonBackendCPUSelector.charge dataWidth base state valid) WordHashCommonBackendCPUSelector.bound WordHashCommonBackendCPUCandidate.bound
    (fun bits=>WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw (selected dataWidth base state valid).1 (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))
    noneCase someCase selection.2.2 (fun bits=>(candidate bits).2.2)
  exact ⟨result.1.1,result.1.2,result.2⟩

theorem valid_after (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base raw state valid).1 :=
  WordHashCommonBackendCPUOptionBind.valid_after (selected dataWidth base state valid)
    (fun bits=>WordHashCommonBackendCPUCandidate.run dataWidth base bits raw (selected dataWidth base state valid).1 (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))
    (Valid dataWidth) (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid)
    (fun bits=>WordHashCommonBackendCPUCandidate.valid_after dataWidth base bits raw (selected dataWidth base state valid).1 (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid))

end DynamicLexBFS.WordHashCommonBackendCPUProducer
