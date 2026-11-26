module
public import WordHashCommonBackendCPUEraseLast

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUQueryFrame
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live round fuel)
open WordHashCommonBackendLookupControl (more)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem guard_stable (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUGuard.after dataWidth location literal comparison logical) := rfl

theorem write_stable (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth destination value logical) := rfl

theorem step_stable (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPULookupStep.after dataWidth base physical logical) := rfl

theorem advance_stable (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPULookupRound.afterAdvance dataWidth base physical logical) := by
  cases firstFlag : (WordHashCommonBackendCPUGuard.profile dataWidth (.argument .initialized) 0 .equal physical).1.2 with
  | true =>
    simp only [WordHashCommonBackendCPULookupRound.afterAdvance,firstFlag,ite_true]
    exact (write_stable _ _ _ _).trans (guard_stable _ _ _ _ _)
  | false =>
    simp only [WordHashCommonBackendCPULookupRound.afterAdvance,firstFlag,Bool.false_eq_true,ite_false]
    cases secondFlag : (WordHashCommonBackendCPUGuard.profile dataWidth (.packet false .control) 6 .less
      (WordHashCommonBackendCPUGuard.profile dataWidth (.argument .initialized) 0 .equal physical).1.1).1.2 with
    | true =>
      simp only [ite_true]
      exact (write_stable _ _ _ _).trans ((step_stable _ _ _ _).trans
        ((guard_stable _ _ _ _ _).trans (guard_stable _ _ _ _ _)))
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact (write_stable _ _ _ _).trans ((guard_stable _ _ _ _ _).trans (guard_stable _ _ _ _ _))

theorem round_stable (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPULookupRound.after dataWidth base physical logical) :=
  (write_stable _ _ _ _).trans (advance_stable _ _ _ _)

attribute [local irreducible] WordHashCommonBackendCPUUnlinkLeaves.frame

theorem lookup_profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPULookupLoop.profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPULookupLoop.profile dataWidth base state).2≤WordHashCommonBackendCPULookupLoop.factor*WordHashCommonBackendLookup.visits base reference := by
  let relation : Live dataWidth → WordHashPhysicalStack.State dataWidth → Prop := fun current target=>
    ∃ view,Rep dataWidth current.val.core.memory view ∧ WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target ∧
      Cache dataWidth (backend dataWidth view) ∧ Stable dataWidth logical view
  have one (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth) (related : relation current target) :
      relation (round dataWidth base current).1.1 (if more target then WordHashPhysicalLoops.stepRaw base.val target else target) ∧
      (round dataWidth base current).1.2= !more target ∧ (round dataWidth base current).2≤WordHashCommonBackendCPULookupLoop.factor := by
    obtain ⟨view,b,c,k,s⟩:=related
    have checked:=WordHashCommonBackendCPULookupRound.ready dataWidth base current.val view target b c k
    exact ⟨⟨WordHashCommonBackendCPULookupRound.after dataWidth base current.val view,checked.1,checked.2.1,checked.2.2.1,
      (round_stable dataWidth base current.val view).trans s⟩,checked.2.2.2.1,checked.2.2.2.2⟩
  have counted (target : WordHashPhysicalStack.State dataWidth) : WordHashCommonBackendLookup.visits base target=
      if more target then 1+WordHashCommonBackendLookup.visits base (WordHashPhysicalLoops.stepRaw base.val target) else 1 := by
    rw [WordHashCommonBackendLookup.visits]
  have actual:=WordHashCommonBackendCPUFuelLoopRefinement.refines (round dataWidth base) (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendCPULookupRound.round_decreases dataWidth base current continuing)
    more (WordHashPhysicalLoops.stepRaw base.val) (WordHashPhysicalLoops.lookup base.val)
    (WordHashCommonBackendLookup.visits base) relation WordHashCommonBackendCPULookupLoop.factor one
    (WordHashCommonBackendLookupControl.physical_lookup_eq dataWidth base) counted state reference ⟨logical,bank,core,cache,rfl⟩
  obtain ⟨following,b,c,k,s⟩:=actual.1
  exact ⟨following,b,c,k,s,actual.2⟩

theorem lookup_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPULookupRuntime.run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPULookupLoop.profile dataWidth base state).2≤WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile reference.store).2 := by
  have actual:=lookup_profile_correct_cost dataWidth base state logical reference bank core cache
  rw [WordHashCommonBackendCPULookupRuntime.erasure] at actual
  obtain ⟨following,b,c,k,s,bounded⟩:=actual
  exact ⟨following,b,c,k,s,Nat.le_trans bounded (Nat.mul_le_mul_left _
    (WordHashCommonBackendLookupCharge.reference_visits_bound dataWidth base reference))⟩

theorem preparation_stable (dataWidth : Nat) (query : Bool)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUPreparation.after dataWidth query physical logical) := by
  unfold Stable WordHashCommonBackendCPUUnlinkLeaves.frame
  rfl

theorem query_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUQuery.run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.query base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUQuery.charge dataWidth base state hword≤WordHashCommonROMNativeCall.allowance+295+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2 := by
  have prepared:=WordHashCommonBackendCPUPreparation.correct_cost dataWidth base true state hword logical reference bank core cache
  obtain ⟨following,b,c,k,s,bounded⟩:=lookup_correct_cost dataWidth base
    (WordHashCommonBackendCPUPreparation.run dataWidth base true state hword)
    (WordHashCommonBackendCPUPreparation.after dataWidth true state.val logical) (WordHashPhysicalKernels.prepareQuery base.val reference)
    prepared.1 prepared.2.1 prepared.2.2.1
  exact ⟨following,b,c,k,s.trans (preparation_stable _ _ _ _),Nat.add_le_add prepared.2.2.2 bounded⟩

attribute [local irreducible] WordHashCommonBackendCPUQuery.run WordHashCommonBackendCPUQuery.charge

theorem searched_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalErase.searched base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUEraseFront.searchedProfile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+743+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode reference)).store).2 := by
  obtain ⟨middle,b,c,k,s,_⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base
    WordHashInteriorEraseCost.originalCode (by repeat' constructor) state logical reference bank core cache
  obtain ⟨following,fb,fc,fk,fs,_⟩:=query_correct_cost dataWidth base
    (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state) hword
    middle (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode reference) b c k
  have same_runtime : (fun current : Live dataWidth=>WordHashCommonBackendCPUQuery.run dataWidth base
      (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) current) hword)=
      (fun current=>WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base current hword) := by
    as_aux_lemma => unfold WordHashCommonBackendCPUEraseFront.searchedRun;rfl
  rw [congrFun same_runtime state] at fb
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalKernels.query base.val
      (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode current))=WordHashPhysicalErase.searched base.val := by
    as_aux_lemma => unfold WordHashPhysicalErase.searched;rfl
  rw [congrFun same_reference reference] at fc
  refine ⟨following,fb,fc,fk,fs.trans s,?_⟩
  have old:=WordHashCommonBackendCPUEraseFront.searched_correct_cost dataWidth base state hword logical reference bank core cache
  exact old.choose_spec.2.2.2

end DynamicLexBFS.WordHashCommonBackendCPUQueryFrame
