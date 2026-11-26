module
public import WordHashCommonBackendRAMUnlinkDescentCycle
public import WordHashCommonBackendRAMResumeProgram
public import WordHashCommonBackendCPUUnwindStep
public import WordHashCommonBackendRAMUnwindComposition

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnwindCycle
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUUnwindDomain (Live)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def testCode (dataWidth : Nat) : WordHashCommonBackendRAMLookupCycle.Code dataWidth :=
  ⟨.sequence (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthTest.code dataWidth)))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))),.equal,.y,.z⟩

def moreCode (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false)
    (WordHashCommonBackendRAMResumeProgram.code dataWidth base)

def code (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendRAMConditionalCycle.Code dataWidth :=
  ⟨testCode dataWidth,moreCode dataWidth base⟩

def testProfile (dataWidth : Nat) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUUnwindDomain.test dataWidth state,
    (WordHashCommonBackendCPUDepthTest.profile dataWidth state.val.val).2)

def moreProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :=
  let lowered:=WordHashCommonBackendCPUUnwindDomain.down dataWidth state
  (WordHashCommonBackendCPUUnwindDomain.resume dataWidth base lowered,
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val).2+
      (WordHashCommonBackendCPUResume.profile dataWidth base lowered.val).2)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMConditionalCycle.profile dataWidth (code dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMConditionalCycle.run dataWidth (code dataWidth base) state

theorem test_map (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendRAMLookupCycle.measureCode dataWidth (testCode dataWidth) state.val.val=
      WordHashCommonBackendRAMUnlinkFlowMap.guard (fun current : Live dataWidth=>current.val.val)
        (testProfile dataWidth state) := by
  apply Prod.ext
  · exact WordHashCommonBackendCPUDepthTest.erasure dataWidth state.val.val
  · rfl

theorem more_map (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action (fun current : Live dataWidth=>current.val.val)
      (moreProfile dataWidth base state)=WordHashCommonBackendCPUTarget.execute (moreCode dataWidth base) state.val.val := by
  exact WordHashCommonBackendRAMUnwindComposition.composed dataWidth base state

theorem reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPUUnwindStep.profile dataWidth base state=
      WordHashCommonBackendRAMConditionalCycle.finish (testProfile dataWidth state) (moreProfile dataWidth base) := by
  cases checked : WordHashCommonBackendCPUUnwindDomain.test dataWidth state with
  | mk following flag =>
    cases flag with
    | true => simp only [WordHashCommonBackendCPUUnwindStep.profile,
        WordHashCommonBackendRAMConditionalCycle.finish,testProfile,checked,ite_true]
    | false => simp only [WordHashCommonBackendCPUUnwindStep.profile,
        WordHashCommonBackendRAMConditionalCycle.finish,testProfile,moreProfile,
        WordHashCommonBackendRAMUnlinkDescentCycle.depthCode,checked,Bool.false_eq_true,ite_false,Nat.add_assoc]

attribute [local irreducible] profile run code WordHashCommonBackendCPUUnwindStep.profile

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    profile dataWidth base state.val.val=WordHashCommonBackendRAMUnlinkFlowMap.guard
      (fun current : Live dataWidth=>current.val.val) (WordHashCommonBackendCPUUnwindStep.profile dataWidth base state) := by
  have mapped:=WordHashCommonBackendRAMConditionalCycle.map_finish (fun current : Live dataWidth=>current.val.val)
    (testProfile dataWidth state) (moreProfile dataWidth base)
    (WordHashCommonBackendCPUTarget.execute (moreCode dataWidth base)) (more_map dataWidth base)
  simpa only [profile,WordHashCommonBackendRAMConditionalCycle.profile,code,test_map,reference] using mapped.symm

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth base state).1=run dataWidth base state := by
  simpa only [profile,run] using WordHashCommonBackendRAMConditionalCycle.erasure dataWidth (code dataWidth base) state

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state.val.val=
      ((WordHashCommonBackendCPUUnwindStep.run dataWidth base state).1.val.val,
        (WordHashCommonBackendCPUUnwindStep.run dataWidth base state).2) := by
  have first {A B : Type} (project : A→B) (left : (B×Bool)×Nat) (right : (A×Bool)×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.guard project right) :
      left.1=(project right.1.1,right.1.2) := by
    exact congrArg Prod.fst same
  exact (erasure dataWidth base state.val.val).symm.trans
    ((first _ _ _ (profile_eq dataWidth base state)).trans
      (congrArg (fun result : Live dataWidth×Bool=>(result.1.val.val,result.2))
        (WordHashCommonBackendCPUUnwindStep.erasure dataWidth base state)))

theorem cost_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state.val.val).2=(WordHashCommonBackendCPUUnwindStep.profile dataWidth base state).2 := by
  have second {A B : Type} (project : A→B) (left : (B×Bool)×Nat) (right : (A×Bool)×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.guard project right) : left.2=right.2 := by
    exact congrArg Prod.snd same
  exact second _ _ _ (profile_eq dataWidth base state)

theorem positive (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    1≤(profile dataWidth base state).2 := by
  simpa only [profile] using WordHashCommonBackendRAMConditionalCycle.positive dataWidth (code dataWidth base) state

end DynamicLexBFS.WordHashCommonBackendRAMUnwindCycle
