module
public import WordHashCommonBackendRAMConditionalCycle
public import WordHashCommonBackendRAMUnlinkAdvance
public import WordHashCommonBackendCPUUnlinkDescentStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkDescentCycle
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def testCode (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendRAMLookupCycle.Code dataWidth :=
  ⟨.sequence (WordHashCommonBackendRAMUnlinkAdvance.code dataWidth base)
    (.sequence (WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .next 0)
      (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next)))),.equal,.y,.z⟩

def depthCode (dataWidth : Nat) (up : Bool) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthProgram.code dataWidth up))

def code (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendRAMConditionalCycle.Code dataWidth :=
  ⟨testCode dataWidth base,depthCode dataWidth true⟩

def testProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUUnlinkRound.run dataWidth base state,
    (WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state).2+
      WordHashCommonBackendCPUUnlinkLeaves.testCharge dataWidth
        (WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state))

def depthProfile (dataWidth : Nat) (up : Bool) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUDepthRuntime.run dataWidth up state,
    (WordHashCommonBackendCPUTarget.execute (depthCode dataWidth up) state.val).2)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMConditionalCycle.profile dataWidth (code dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMConditionalCycle.run dataWidth (code dataWidth base) state

theorem depth_map (dataWidth : Nat) (up : Bool) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val (depthProfile dataWidth up state)=
      WordHashCommonBackendCPUTarget.execute (depthCode dataWidth up) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPUDepthRuntime.erasure dataWidth up state.val).symm
  · rfl

theorem tested (dataWidth : Nat) (source : Live dataWidth×Nat) :
    WordHashCommonBackendRAMLookupComposition.finish dataWidth
      (WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val source)=
      WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val
        (WordHashCommonBackendCPUUnlinkLeaves.test dataWidth source.1,
          source.2+WordHashCommonBackendCPUUnlinkLeaves.testCharge dataWidth source.1) := by
  apply Prod.ext
  · exact WordHashCommonBackendCPURoundRuntime.test_erasure dataWidth source.1.val
  · rfl

theorem test_map (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendRAMLookupCycle.measureCode dataWidth (testCode dataWidth base) state.val=
      WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val (testProfile dataWidth base state) := by
  have compiled : WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkAdvance.code dataWidth base) state.val=
      WordHashCommonBackendRAMUnlinkAdvance.profile dataWidth base state.val := by
    rfl
  have same:=(WordHashCommonBackendRAMLookupCycle.measured_sequence dataWidth
    (WordHashCommonBackendRAMUnlinkAdvance.code dataWidth base) state.val).trans
      (congrArg (WordHashCommonBackendRAMLookupComposition.finish dataWidth)
        (compiled.trans (WordHashCommonBackendRAMUnlinkAdvance.profile_eq dataWidth base state)))
  have mapped:=tested dataWidth (WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state)
  simpa only [testCode,testProfile,WordHashCommonBackendCPUUnlinkRound.run,
    WordHashCommonBackendCPUUnlinkAdvance.erasure] using same.trans mapped

theorem reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base state=
      WordHashCommonBackendRAMConditionalCycle.finish (testProfile dataWidth base state) (depthProfile dataWidth true) := by
  cases checked : WordHashCommonBackendCPUUnlinkRound.run dataWidth base state with
  | mk following flag =>
    cases flag with
    | true => simp only [WordHashCommonBackendCPUUnlinkDescentStep.profile,
        WordHashCommonBackendRAMConditionalCycle.finish,testProfile,checked,ite_true]
    | false => simp only [WordHashCommonBackendCPUUnlinkDescentStep.profile,
        WordHashCommonBackendRAMConditionalCycle.finish,testProfile,depthProfile,depthCode,checked,Bool.false_eq_true,ite_false]

attribute [local irreducible] profile run code
  WordHashCommonBackendCPUUnlinkDescentStep.profile

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    profile dataWidth base state.val=WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val
      (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base state) := by
  have mapped:=WordHashCommonBackendRAMConditionalCycle.map_finish Subtype.val
    (testProfile dataWidth base state) (depthProfile dataWidth true)
    (WordHashCommonBackendCPUTarget.execute (depthCode dataWidth true)) (depth_map dataWidth true)
  simpa only [profile,WordHashCommonBackendRAMConditionalCycle.profile,code,test_map,reference] using mapped.symm

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth base state).1=run dataWidth base state := by
  simpa only [profile,run] using WordHashCommonBackendRAMConditionalCycle.erasure dataWidth (code dataWidth base) state

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state.val=
      ((WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base state).1.val,
        (WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base state).2) := by
  have first {A B : Type} (project : A→B) (left : (B×Bool)×Nat) (right : (A×Bool)×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.guard project right) :
      left.1=(project right.1.1,right.1.2) := by
    exact congrArg Prod.fst same
  exact (erasure dataWidth base state.val).symm.trans
    ((first Subtype.val _ _ (profile_eq dataWidth base state)).trans
      (congrArg (fun result : Live dataWidth×Bool=>(result.1.val,result.2))
        (WordHashCommonBackendCPUUnlinkDescentStep.erasure dataWidth base state)))

theorem cost_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state.val).2=(WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base state).2 := by
  have second {A B : Type} (project : A→B) (left : (B×Bool)×Nat) (right : (A×Bool)×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.guard project right) : left.2=right.2 := by
    exact congrArg Prod.snd same
  exact second Subtype.val _ _ (profile_eq dataWidth base state)

theorem positive (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    1≤(profile dataWidth base state).2 := by
  simpa only [profile] using WordHashCommonBackendRAMConditionalCycle.positive dataWidth (code dataWidth base) state

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkDescentCycle
