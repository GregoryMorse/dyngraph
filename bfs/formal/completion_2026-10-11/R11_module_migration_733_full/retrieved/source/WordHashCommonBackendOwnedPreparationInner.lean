module
public import WordHashCommonBackendOwnedPreparationFinish
public import WordHashCommonBackendOwnedTarget
public import WordHashCommonBackendOwnedFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationInner
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedBranchReturn (prepend branch)

def later (width : Nat) (limit : Word width) (supply : Option (Word width)) (state : State width) : (State width×Option (Frame width))×Nat :=
  let selected:=WordHashCommonBackendOwnedTarget.run width state
  let finished:=WordHashCommonBackendOwnedPreparationFinish.run width limit supply selected.1.2 selected.1.1
  prepend (selected.1.1,selected.2) finished

def laterReference {width : Nat} (limit : Word width) (supply : Option (Word width)) (physical : WordHashPhysicalControl.State width) :=
  let selected:=WordHashCommonBackendOwnedTarget.reference physical
  WordHashCommonBackendOwnedPreparationFinish.reference limit supply selected.2 selected.1

def laterBound : Nat := 110+WordHashCommonBackendOwnedPreparationFinish.bound

def continueRun (width : Nat) (limit : Word width) (supply : Option (Word width)) (state : State width) : (State width×Option (Frame width))×Nat :=
  let tested:=WordHashCommonBackendOwnedEraseGuards.guard width (.register (.frame .current .tag)) (.literal 1) .equal state
  branch tested (WordHashCommonBackendOwnedFrameReturn.readSome width) (later width limit supply)

def condition {width : Nat} (physical : WordHashPhysicalControl.State width) : Bool :=
  WordHashCommonBackendGuard.reference .equal
    (WordHashCommonBackendPairGuard.meaning (.register (.frame .current .tag)) physical.core)
    (WordHashCommonBackendPairGuard.meaning (.literal 1) physical.core)

def continueReference {width : Nat} (limit : Word width) (supply : Option (Word width)) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Frame width) :=
  if condition physical then (physical,some (WordHashFlatABI.view physical.core.store).frame) else laterReference limit supply physical

def continueBound : Nat := 15+max 348 laterBound+1

def run (width : Nat) (limit : Word width) (supply : Option (Word width)) (state : State width) : (State width×Option (Frame width))×Nat :=
  let normalized:=WordHashCommonBackendOwnedFrame.run width .normalize state
  let continued:=continueRun width limit supply normalized.1
  prepend normalized continued

def reference {width : Nat} (limit : Word width) (supply : Option (Word width)) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  continueReference limit supply (WordHashCommonBackendOwnedFrame.reference .normalize input physical)

def bound : Nat := WordHashCommonBackendOwnedFrame.bound+continueBound

attribute [local irreducible] WordHashCommonBackendOwnedTarget.run WordHashCommonBackendOwnedPreparationFinish.run
  WordHashCommonBackendOwnedEraseGuards.guard WordHashCommonBackendOwnedFrameReturn.readSome
  WordHashCommonBackendOwnedFrame.run branch

theorem later_correct_cost (width : Nat) (limit : Word width) (supply : Option (Word width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (later width limit supply state).1.1.current.control (laterReference limit supply physical).1 ∧
    Cache width (later width limit supply state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (later width limit supply state).1.1 input ∧
    (later width limit supply state).1.2=(laterReference limit supply physical).2 ∧ (later width limit supply state).2≤laterBound := by
  let selected:=WordHashCommonBackendOwnedTarget.run width state
  let finished:=WordHashCommonBackendOwnedPreparationFinish.run width limit supply selected.1.2 selected.1.1
  have hs:=WordHashCommonBackendOwnedTarget.run_correct_cost width state input physical h cache owned hword
  have hf:=WordHashCommonBackendOwnedPreparationFinish.run_correct_cost width limit supply selected.1.2 selected.1.1
    input (WordHashCommonBackendOwnedTarget.reference physical).1 hs.1 hs.2.1 hs.2.2.1 hword
  have same : WordHashCommonBackendOwnedPreparationFinish.reference limit supply selected.1.2
      (WordHashCommonBackendOwnedTarget.reference physical).1=laterReference limit supply physical := by
    rw [hs.2.2.2.1]
    rfl
  rw [same] at hf
  have fields : (later width limit supply state).1=finished.1 ∧
      (later width limit supply state).2=selected.2+finished.2 :=
    WordHashCommonBackendOwnedBranchReturn.prefix_fields (selected.1.1,selected.2) finished
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact hf.1
  · rw [fields.1];exact hf.2.1
  · rw [fields.1];exact hf.2.2.1
  · rw [fields.1];exact hf.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add hs.2.2.2.2 hf.2.2.2.2

attribute [local irreducible] later

theorem continue_correct_cost (width : Nat) (limit : Word width) (supply : Option (Word width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (continueRun width limit supply state).1.1.current.control (continueReference limit supply physical).1 ∧
    Cache width (continueRun width limit supply state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (continueRun width limit supply state).1.1 input ∧
    (continueRun width limit supply state).1.2=(continueReference limit supply physical).2 ∧
    (continueRun width limit supply state).2≤continueBound := by
  let tested:=WordHashCommonBackendOwnedEraseGuards.guard width (.register (.frame .current .tag)) (.literal 1) .equal state
  have ht:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width (.register (.frame .current .tag)) (.literal 1) .equal
    state input physical h cache owned
  have hy:=WordHashCommonBackendOwnedFrameReturn.read_correct_cost width tested.1.1 input physical ht.1 ht.2.1 ht.2.2.1
  have hn:=later_correct_cost width limit supply tested.1.1 input physical ht.1 ht.2.1 ht.2.2.1 hword
  let post : State width→Option (Frame width)→Prop:=fun current output=>
    Rep current.current.control (continueReference limit supply physical).1 ∧ Cache width current.current.control.bank.bank.backend ∧
    OwnedRep current input ∧ output=(continueReference limit supply physical).2
  have yesPost : tested.1.2=true→post (WordHashCommonBackendOwnedFrameReturn.readSome width tested.1.1).1.1
      (WordHashCommonBackendOwnedFrameReturn.readSome width tested.1.1).1.2 := by
    intro choice
    have flag:=ht.2.2.2.1.symm.trans choice
    have same : continueReference limit supply physical=(physical,some (WordHashFlatABI.view physical.core.store).frame) := by
      unfold continueReference condition
      rw [flag]
      rfl
    change Rep _ (continueReference limit supply physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩
  have noPost : tested.1.2=false→post (later width limit supply tested.1.1).1.1 (later width limit supply tested.1.1).1.2 := by
    intro choice
    have flag:=ht.2.2.2.1.symm.trans choice
    have same : continueReference limit supply physical=laterReference limit supply physical := by
      unfold continueReference condition
      rw [flag]
      rfl
    change Rep _ (continueReference limit supply physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩
  have result:=WordHashCommonBackendOwnedBranchReturn.branch_correct tested
    (WordHashCommonBackendOwnedFrameReturn.readSome width) (later width limit supply) post 15 348 laterBound
    yesPost noPost ht.2.2.2.2 hy.2.2.2.2 hn.2.2.2.2
  exact ⟨result.1.1,result.1.2.1,result.1.2.2.1,result.1.2.2.2,result.2⟩

attribute [local irreducible] continueRun

theorem run_correct_cost (width : Nat) (limit : Word width) (supply : Option (Word width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width limit supply state).1.1.current.control (reference limit supply input physical).1 ∧
    Cache width (run width limit supply state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width limit supply state).1.1 input ∧
    (run width limit supply state).1.2=(reference limit supply input physical).2 ∧ (run width limit supply state).2≤bound := by
  let normalized:=WordHashCommonBackendOwnedFrame.run width .normalize state
  let continued:=continueRun width limit supply normalized.1
  have hn:=WordHashCommonBackendOwnedFrame.run_correct_cost width .normalize state input physical h cache owned
  have hc:=continue_correct_cost width limit supply normalized.1 input
    (WordHashCommonBackendOwnedFrame.reference .normalize input physical) hn.1 hn.2.1 hn.2.2.1 hword
  have fields : (run width limit supply state).1=continued.1 ∧
      (run width limit supply state).2=normalized.2+continued.2 :=
    WordHashCommonBackendOwnedBranchReturn.prefix_fields normalized continued
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact hc.1
  · rw [fields.1];exact hc.2.1
  · rw [fields.1];exact hc.2.2.1
  · rw [fields.1];exact hc.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add hn.2.2.2 hc.2.2.2.2

theorem later_reference_actual (width : Nat) (limit : Word width) (supply : Option (Word width))
    (physical : WordHashPhysicalControl.State width) :
    ((laterReference limit supply physical).1.core,(laterReference limit supply physical).2)=
      let selected:=WordHashPhysicalPreparation.target physical.core
      WordHashPhysicalPreparation.finish limit supply selected.2 selected.1 :=
  WordHashCommonBackendOwnedPreparationFinish.reference_actual width limit supply
    (WordHashCommonBackendOwnedTarget.reference physical).2 (WordHashCommonBackendOwnedTarget.reference physical).1

theorem condition_actual (width : Nat) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    condition physical=WordHashInteriorSelector.test physical.core.store .migrating := by
  have one:=WordHashLookupPacket.word_value width 1 (by omega : 1<2^width)
  simp only [condition,WordHashCommonBackendGuard.reference,WordHashCommonBackendPairGuard.meaning,
    WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot,WordHashInteriorSelector.test,one]

theorem reference_actual (width : Nat) (limit : Word width) (supply : Option (Word width))
    (input : Input width) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    ((reference limit supply input physical).1.core,(reference limit supply input physical).2)=
      WordHashPhysicalPreparation.inner limit input.frame supply physical.core := by
  simp only [reference,continueReference,condition_actual width _ hword]
  unfold WordHashPhysicalPreparation.inner
  dsimp only
  rw [←WordHashCommonBackendOwnedFrame.normalize_exact width input physical]
  cases choice : WordHashInteriorSelector.test
      (WordHashCommonBackendOwnedFrame.reference .normalize input physical).core.store .migrating with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact later_reference_actual width limit supply (WordHashCommonBackendOwnedFrame.reference .normalize input physical)
  | true =>
    simp only [ite_true]
    rfl

theorem run_ready (width : Nat) (limit : Word width) (supply : Option (Word width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width limit supply state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width limit supply state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference limit supply input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationInner
