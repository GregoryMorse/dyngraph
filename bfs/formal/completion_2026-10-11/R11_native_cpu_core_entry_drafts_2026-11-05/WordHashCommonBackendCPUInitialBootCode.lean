module
public import WordHashCommonBackendCPUInitialCounterCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialBootCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend register)

def saveCode (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.argument .live)))
    (.instruction (.move (.existing .limit) (register (.extra .value))))

def saved (dataWidth : Nat) (state : State dataWidth) : State dataWidth :=
  ⟨(WordHashCommonBackendControlLimit.save dataWidth state.current).1,state.owned⟩

def ingressed (dataWidth : Nat) (state : State dataWidth) : State dataWidth :=
  WordHashCommonBackendCPUInitialInputCode.lift dataWidth (saved dataWidth state)
    (WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources (saved dataWidth state).current.control.bank.bank).1

def copied (dataWidth : Nat) (state : State dataWidth) : State dataWidth :=
  (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).1

def code (dataWidth : Nat) : Program dataWidth :=
  .sequence (saveCode dataWidth) (.sequence
    (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources)
    (.sequence (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)
      (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitialInputCode.code
  WordHashCommonBackendCPUInitialCounterCode.code WordHashCommonBackendCPUProgram.ownedCopies
  WordHashCommonBackendCPUActionSetup.sourceCode WordHashCommonBackendOwnedCaller.start WordHashCommonBackendOwnedCaller.build
  WordHashCommonBackendOwnedCaller.withIngress WordHashCommonBackendOwnedCaller.withControl WordHashCommonBackendOwnedCaller.copies
  WordHashCommonBackendIncomingBuild.profile WordHashCommonBackendControlInit.profile WordHashCommonBackendControlInit.boot

theorem save_effect_cost (dataWidth : Nat) (state : State dataWidth) :
    (logical (saveCode dataWidth) state).1=saved dataWidth state ∧
      (logical (saveCode dataWidth) state).2≤(WordHashCommonBackendControlLimit.save dataWidth state.current).2 := by
  have first:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register (.argument .live))) state
  constructor
  · change (WordHashCommonBackendCPUInstructions.logical (.move (.existing .limit) (register (.extra .value)))
      (logical (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.argument .live))) state).1)=_
    rw [first.1]
    rfl
  · change (logical (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.argument .live))) state).2+1≤
      (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth (.register (.argument .live))) (backend dataWidth state)).2+1
    exact Nat.add_le_add first.2 (Nat.le_refl 1)

theorem save_safe (dataWidth : Nat) (state : State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) : Safe (saveCode dataWidth) state :=
  ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth (.register (.argument .live)) state cache,True.intro⟩

theorem effect_cost (dataWidth : Nat) (state : State dataWidth) :
    (logical (code dataWidth) state).1=(WordHashCommonBackendOwnedCaller.boot dataWidth state).1 ∧
      (logical (code dataWidth) state).2≤(WordHashCommonBackendOwnedCaller.boot dataWidth state).2 := by
  have first:=save_effect_cost dataWidth state
  have incoming:=WordHashCommonBackendCPUInitialInputCode.effect_cost dataWidth WordHashCommonBackendIngress.sources (saved dataWidth state)
  have copies:=WordHashCommonBackendCPUProgram.owned_copies_logical dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)
  have counters:=WordHashCommonBackendCPUInitialCounterCode.effect_cost dataWidth WordHashCommonBackendControlState.counters (copied dataWidth state)
  have ingressState (before : State dataWidth) (incoming : WordHashCommonBackendIngress.State dataWidth×Nat) :
      (WordHashCommonBackendOwnedCaller.withIngress dataWidth before incoming).1=
        WordHashCommonBackendCPUInitialInputCode.lift dataWidth before incoming.1 := by
    unfold WordHashCommonBackendCPUInitialInputCode.lift WordHashCommonBackendOwnedCaller.withIngress
    rfl
  have ingressCost (before : State dataWidth) (incoming : WordHashCommonBackendIngress.State dataWidth×Nat) :
      (WordHashCommonBackendOwnedCaller.withIngress dataWidth before incoming).2=incoming.2 := by
    unfold WordHashCommonBackendOwnedCaller.withIngress
    rfl
  have assembled (before : State dataWidth) (initialized : WordHashCommonBackendControlState.State dataWidth×Nat) :
      WordHashCommonBackendCPUContextCounterCode.lift dataWidth before initialized.1=
        (WordHashCommonBackendOwnedCaller.withControl dataWidth before initialized).1 := by
    unfold WordHashCommonBackendCPUContextCounterCode.lift WordHashCommonBackendOwnedCaller.withControl
      WordHashCommonBackendControlLimit.replaceControl
    rfl
  have initializedCost (before : State dataWidth) (initialized : WordHashCommonBackendControlState.State dataWidth×Nat) :
      (WordHashCommonBackendOwnedCaller.withControl dataWidth before initialized).2=initialized.2 := by
    unfold WordHashCommonBackendOwnedCaller.withControl WordHashCommonBackendControlLimit.replaceControl
    rfl
  have prefixState : (WordHashCommonBackendOwnedCaller.start dataWidth state).1=copied dataWidth state := by
    unfold WordHashCommonBackendOwnedCaller.start
    change (WordHashCommonBackendOwnedCaller.build dataWidth (saved dataWidth state)).1=copied dataWidth state
    unfold WordHashCommonBackendOwnedCaller.build
    dsimp only
    rw [ingressState]
    rfl
  have prefixCost : (WordHashCommonBackendOwnedCaller.start dataWidth state).2=
      (WordHashCommonBackendControlLimit.save dataWidth state.current).2+
        ((WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources (saved dataWidth state).current.control.bank.bank).2+
          (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).2) := by
    unfold WordHashCommonBackendOwnedCaller.start
    change (WordHashCommonBackendControlLimit.save dataWidth state.current).2+
      (WordHashCommonBackendOwnedCaller.build dataWidth (saved dataWidth state)).2=_
    unfold WordHashCommonBackendOwnedCaller.build
    dsimp only
    rw [ingressCost,ingressState]
    rfl
  constructor
  · change (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)
      (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)
        (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources)
          (logical (saveCode dataWidth) state).1).1).1).1=_
    rw [first.1,incoming.1]
    change (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)
      (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources) (ingressed dataWidth state)).1).1=_
    rw [copies]
    change (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters) (copied dataWidth state)).1=_
    rw [counters.1]
    rw [assembled]
    unfold WordHashCommonBackendOwnedCaller.boot
    dsimp only
    rw [prefixState]
    unfold WordHashCommonBackendControlInit.boot
    rfl
  · have expectedCost : (WordHashCommonBackendOwnedCaller.boot dataWidth state).2=
        ((WordHashCommonBackendControlLimit.save dataWidth state.current).2+
          ((WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources (saved dataWidth state).current.control.bank.bank).2+
            (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).2))+
          (WordHashCommonBackendControlInit.profile dataWidth WordHashCommonBackendControlState.counters (copied dataWidth state).current.control).2 := by
      unfold WordHashCommonBackendOwnedCaller.boot
      dsimp only
      rw [initializedCost,prefixCost,prefixState]
      unfold WordHashCommonBackendControlInit.boot
      rfl
    rw [expectedCost]
    change (logical (saveCode dataWidth) state).2+
      ((logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources) (logical (saveCode dataWidth) state).1).2+
        ((logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)
          (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources) (logical (saveCode dataWidth) state).1).1).2+
          (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)
            (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources)
              (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources) (logical (saveCode dataWidth) state).1).1).1).2))≤_
    rw [first.1,incoming.1]
    change (logical (saveCode dataWidth) state).2+
      ((logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources) (saved dataWidth state)).2+
        ((logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources) (ingressed dataWidth state)).2+
          (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters)
            (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth WordHashCommonBackendIngress.sources) (ingressed dataWidth state)).1).2))≤_
    rw [copies]
    change (logical (saveCode dataWidth) state).2+
      ((logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth WordHashCommonBackendIngress.sources) (saved dataWidth state)).2+
        ((WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).2+
          (logical (WordHashCommonBackendCPUInitialCounterCode.code dataWidth WordHashCommonBackendControlState.counters) (copied dataWidth state)).2))≤_
    have scalar (a b c d A B D : Nat) (ha : a≤A) (hb : b≤B) (hd : d≤D) : a+(b+(c+d))≤(A+(B+c))+D := by
      as_aux_lemma => omega
    exact scalar _ _ _ _ _ _ _ first.2 incoming.2 counters.2

theorem safe (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth state) physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) : Safe (code dataWidth) state := by
  have first:=WordHashCommonBackendControlLimit.save_refines dataWidth state.current physical core cache
  have incoming:=WordHashCommonBackendIncomingBuild.profile_refines dataWidth WordHashCommonBackendIngress.sources
    (saved dataWidth state).current.control.bank.bank physical first.1 first.2.1
  have held:=WordHashCommonBackendOwnedCaller.copies_current dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)
  have copiedCore : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (copied dataWidth state)) physical := by
    change WordHashCommonBackendCore.CoreRep dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).1.current.control.bank.bank.backend physical
    rw [held]
    simpa only [ingressed,WordHashCommonBackendCPUInitialInputCode.lift,WordHashCommonBackendOwnedCaller.withIngress] using incoming.1
  have copiedCache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth (copied dataWidth state)) := by
    change WordHashCommonBackendRepresentation.Cache dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendIngress.sources (ingressed dataWidth state)).1.current.control.bank.bank.backend
    rw [held]
    simpa only [ingressed,WordHashCommonBackendCPUInitialInputCode.lift,WordHashCommonBackendOwnedCaller.withIngress] using incoming.2.1
  refine ⟨save_safe dataWidth state cache,?_⟩
  rw [(save_effect_cost dataWidth state).1]
  refine ⟨WordHashCommonBackendCPUInitialInputCode.safe dataWidth WordHashCommonBackendIngress.sources _ physical first.1 first.2.1,?_⟩
  rw [(WordHashCommonBackendCPUInitialInputCode.effect_cost dataWidth WordHashCommonBackendIngress.sources (saved dataWidth state)).1]
  refine ⟨WordHashCommonBackendCPUProgram.owned_copies_safe dataWidth WordHashCommonBackendIngress.sources _,?_⟩
  rw [WordHashCommonBackendCPUProgram.owned_copies_logical]
  exact WordHashCommonBackendCPUInitialCounterCode.safe dataWidth WordHashCommonBackendControlState.counters _ physical copiedCore copiedCache

end DynamicLexBFS.WordHashCommonBackendCPUInitialBootCode
