module
public import WordHashCommonBackendCPUUnlinkFlowRefinement

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkAdvanceDiagnostic
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable Marked guard guardCharge tag tagCharge continueRun continueCharge)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def guardProfile (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth) :=
  (guard dataWidth location state,guardCharge dataWidth location state)
def pairProfile (dataWidth : Nat) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal state,
    WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal state)
def kernelProfile (dataWidth : Nat) (kernel : WordHashBankFootprint.Kernel) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel kernel) state,
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel kernel))) state.val).2)
def continueProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := (continueRun dataWidth base state,continueCharge dataWidth base state)
def tagProfile (dataWidth : Nat) (flag : Bool) (state : Live dataWidth) := (tag dataWidth flag state,tagCharge dataWidth flag state)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendUnlinkFlow.flow
    (guardProfile dataWidth (.argument .initialized)) (guardProfile dataWidth (.packet false .cursor))
    (guardProfile dataWidth (.packet false .nodeTag)) (pairProfile dataWidth)
    (kernelProfile dataWidth .recordLoad) (kernelProfile dataWidth .unlinkClear) (continueProfile dataWidth base)
    (tagProfile dataWidth false) (tagProfile dataWidth true) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let fueled:=guard dataWidth (.argument .initialized) state
  if fueled.2 then tag dataWidth false fueled.1 else
    let nullable:=guard dataWidth (.packet false .cursor) fueled.1
    if nullable.2 then tag dataWidth false nullable.1 else
      let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .recordLoad) nullable.1
      let missing:=guard dataWidth (.packet false .nodeTag) loaded
      if missing.2 then tag dataWidth false missing.1 else
        let matched:=WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1
        if matched.2 then tag dataWidth false (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .unlinkClear) matched.1)
        else tag dataWidth true (continueRun dataWidth base matched.1)

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Nat := (profile dataWidth base state).2
def decisionPair {dataWidth : Nat} : WordHashUnlinkMachine.Decision dataWidth → WordHashPhysicalStack.State dataWidth × Bool
  | .halt reference => (reference,false)
  | .more reference => (reference,true)

theorem expected_eq (dataWidth : Nat) (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUUnlinkFlowRefinement.outcome
      (fun target=>WordHashCommonBackendGuard.reference .equal (target.store.registers (.argument .initialized)) (word dataWidth 0))
      (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull target.store)
      (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing target.store)
      (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch target.store)
      (WordHashUnlinkMachine.kernel base.val .recordLoad) (WordHashUnlinkMachine.kernel base.val .unlinkClear)
      (WordHashUnlinkMachine.continueLoaded base.val) reference=decisionPair (WordHashUnlinkMachine.advance base.val reference) := by
  have zero : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  by_cases stopped : (reference.store.registers (.argument .initialized)).val=0
  · simp only [WordHashCommonBackendCPUUnlinkFlowRefinement.outcome,WordHashUnlinkMachine.advance,
      WordHashCommonBackendGuard.reference,zero,WordHashInteriorLookup.fuel,stopped,decide_true,ite_true,decisionPair]
  · simp only [WordHashCommonBackendCPUUnlinkFlowRefinement.outcome,WordHashUnlinkMachine.advance,
      WordHashCommonBackendGuard.reference,zero,WordHashInteriorLookup.fuel,stopped,decide_false,Bool.false_eq_true,ite_false]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem matches_iff (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (decision : WordHashUnlinkMachine.Decision dataWidth) :
    WordHashCommonBackendUnlinkAdvance.Matches dataWidth (backend dataWidth logical) decision ↔
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) (decisionPair decision).1 ∧ Marked dataWidth logical (decisionPair decision).2 := by
  cases decision <;> rfl

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendUnlinkAdvance.Matches dataWidth (backend dataWidth following) (WordHashUnlinkMachine.advance base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ (profile dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+2706 := by
  let cached := fun view : WordHashCommonBackendOwnedCaller.State dataWidth=>Cache dataWidth (backend dataWidth view) ∧ Stable dataWidth logical view
  have guards (location : WordHashCallerIR.Location) (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (cache : cached view) :
      ∃ following, Rep dataWidth (guardProfile dataWidth location current).1.1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) target ∧ cached following ∧
        (guardProfile dataWidth location current).1.2=WordHashCommonBackendGuard.reference .equal (target.store.registers location) (word dataWidth 0) ∧
        (guardProfile dataWidth location current).2≤77 := by
    obtain ⟨following,b,c,k,s,out,cost⟩:=WordHashCommonBackendCPUUnlinkLeaves.guard_correct_cost dataWidth location current view target bank core cache.1
    exact ⟨following,b,c,⟨k,s.trans cache.2⟩,out,cost⟩
  have kernels (kernel : WordHashBankFootprint.Kernel) (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (cache : cached view) :
      ∃ following, Rep dataWidth (kernelProfile dataWidth kernel current).1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.kernel base.val kernel target) ∧ cached following ∧
        (kernelProfile dataWidth kernel current).2≤WordHashCommonROMNativeCall.allowance+55 := by
    obtain ⟨following,b,c,k,s,cost⟩:=WordHashCommonBackendCPUUnlinkLeaves.kernel_correct_cost dataWidth base kernel current view target bank core cache.1
    exact ⟨following,b,c,⟨k,s.trans cache.2⟩,cost⟩
  have tags (flag : Bool) (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (cache : cached view) :
      ∃ following, Rep dataWidth (tagProfile dataWidth flag current).1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) target ∧ cached following ∧ Marked dataWidth following flag ∧
        (tagProfile dataWidth flag current).2≤8 := by
    obtain ⟨following,b,c,k,s,m,cost⟩:=WordHashCommonBackendCPUUnlinkLeaves.tag_correct_cost dataWidth flag current view target bank core cache.1
    exact ⟨following,b,c,⟨k,s.trans cache.2⟩,m,cost⟩
  have matched (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (cache : cached view) :
      ∃ following, Rep dataWidth (pairProfile dataWidth current).1.1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) target ∧ cached following ∧
        (pairProfile dataWidth current).1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch target.store ∧ (pairProfile dataWidth current).2≤117 := by
    obtain ⟨following,b,c,k,s,out,cost⟩:=WordHashCommonBackendCPUUnlinkLeaves.pair_correct_cost dataWidth
      (.register (.packet false .key)) (.register (.packet false .query)) current view target bank core cache.1
    exact ⟨following,b,c,⟨k,s.trans cache.2⟩,out,cost⟩
  have proceeded (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (cache : cached view) :
      ∃ following, Rep dataWidth (continueProfile dataWidth base current).1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.continueLoaded base.val target) ∧ cached following ∧
        (continueProfile dataWidth base current).2≤WordHashCommonROMNativeCall.allowance+2295 := by
    obtain ⟨following,b,c,k,s,cost⟩:=WordHashCommonBackendCPUUnlinkLeaves.continue_correct_cost dataWidth base current view target bank core cache.1
    exact ⟨following,b,c,⟨k,s.trans cache.2⟩,cost⟩
  have actual:=WordHashCommonBackendCPUUnlinkFlowRefinement.compose
    (fun (current : Live dataWidth) view=>Rep dataWidth current.val.core.memory view)
    (fun view (target : WordHashPhysicalStack.State dataWidth)=>WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target)
    cached (Marked dataWidth)
    (guardProfile dataWidth (.argument .initialized)) (guardProfile dataWidth (.packet false .cursor))
    (guardProfile dataWidth (.packet false .nodeTag)) (pairProfile dataWidth)
    (kernelProfile dataWidth .recordLoad) (kernelProfile dataWidth .unlinkClear) (continueProfile dataWidth base)
    (tagProfile dataWidth false) (tagProfile dataWidth true)
    (fun target=>WordHashCommonBackendGuard.reference .equal (target.store.registers (.argument .initialized)) (word dataWidth 0))
    (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull target.store)
    (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing target.store)
    (fun target=>WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch target.store)
    (WordHashUnlinkMachine.kernel base.val .recordLoad) (WordHashUnlinkMachine.kernel base.val .unlinkClear) (WordHashUnlinkMachine.continueLoaded base.val)
    WordHashCommonROMNativeCall.allowance (guards (.argument .initialized)) (guards (.packet false .cursor))
    (guards (.packet false .nodeTag)) matched (kernels .recordLoad) (kernels .unlinkClear) proceeded (tags false) (tags true)
    state logical reference bank core ⟨cache,rfl⟩
  rw [expected_eq] at actual
  obtain ⟨following,b,c,k,m,cost⟩:=actual
  exact ⟨following,b,(matches_iff dataWidth following _).2 ⟨c,m⟩,k.1,k.2,cost⟩

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (profile dataWidth base state).1=run dataWidth base state := by
  have erase {State : Type} (fuel nullable missing matched : State → (State × Bool) × Nat)
      (load clear proceed done again : State → State × Nat) (input : State) :
      (WordHashCommonBackendUnlinkFlow.flow fuel nullable missing matched load clear proceed done again input).1=
        (if (fuel input).1.2 then (done (fuel input).1.1).1 else
          if (nullable (fuel input).1.1).1.2 then (done (nullable (fuel input).1.1).1.1).1 else
            if (missing (load (nullable (fuel input).1.1).1.1).1).1.2 then
              (done (missing (load (nullable (fuel input).1.1).1.1).1).1.1).1 else
              if (matched (missing (load (nullable (fuel input).1.1).1.1).1).1.1).1.2 then
                (done (clear (matched (missing (load (nullable (fuel input).1.1).1.1).1).1.1).1.1).1).1 else
                (again (proceed (matched (missing (load (nullable (fuel input).1.1).1.1).1).1.1).1.1).1).1) := by
    as_aux_lemma =>
      unfold WordHashCommonBackendUnlinkFlow.flow
      dsimp only
      split
      · simp_all
      · split
        · simp_all
        · split
          · simp_all
          · split <;> simp_all
  exact erase (guardProfile dataWidth (.argument .initialized))
    (guardProfile dataWidth (.packet false .cursor)) (guardProfile dataWidth (.packet false .nodeTag))
    (pairProfile dataWidth) (kernelProfile dataWidth .recordLoad) (kernelProfile dataWidth .unlinkClear)
    (continueProfile dataWidth base) (tagProfile dataWidth false) (tagProfile dataWidth true) state

attribute [local irreducible] profile run


-- Diagnostic probe: exact_statement_type_identity
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (_bank : Rep dataWidth state.val.core.memory logical) (_core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (_cache : Cache dataWidth (backend dataWidth logical)) :
    (    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendUnlinkAdvance.Matches dataWidth (backend dataWidth following) (WordHashUnlinkMachine.advance base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706) → (    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendUnlinkAdvance.Matches dataWidth (backend dataWidth following) (WordHashUnlinkMachine.advance base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706) := by
  intro checked
  exact checked

-- Diagnostic probe: cost_type_identity
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706) → (charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706) := by
  intro checked
  exact checked

-- Diagnostic probe: memory_type_identity
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (following : WordHashCommonBackendOwnedCaller.State dataWidth) :
    Rep dataWidth (run dataWidth base state).val.core.memory following → Rep dataWidth (run dataWidth base state).val.core.memory following := by
  intro checked
  exact checked

-- Diagnostic probe: cost_projection_from_checked_profile
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706 := by
  obtain ⟨_,_,_,_,_,bounded⟩:=profile_correct_cost dataWidth base state logical reference bank core cache
  exact bounded

-- Diagnostic probe: memory_projection_from_checked_erasure
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following := by
  obtain ⟨following,banked,_,_,_,_⟩:=profile_correct_cost dataWidth base state logical reference bank core cache
  refine ⟨following,?_⟩
  have same : (profile dataWidth base state).1.val.core.memory=(run dataWidth base state).val.core.memory :=
    congrArg (fun next : Live dataWidth => next.val.core.memory) (erasure dataWidth base state)
  exact same ▸ banked

-- Diagnostic probe: charge_definitional_equality
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    charge dataWidth base state=(profile dataWidth base state).2 := by
  rfl

-- Diagnostic probe: profile_cost_projection_without_charge_alias
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    (profile dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+2706 := by
  exact (profile_correct_cost dataWidth base state logical reference bank core cache).choose_spec.2.2.2.2

-- Diagnostic probe: charge_projection_with_explicit_unfolding
example (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    charge dataWidth base state≤2*WordHashCommonROMNativeCall.allowance+2706 := by
  unfold charge
  exact (profile_correct_cost dataWidth base state logical reference bank core cache).choose_spec.2.2.2.2

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkAdvanceDiagnostic
