module
public import WordHashCommonBackendOwnedPreparationLoad
public import WordHashCommonBackendOwnedPreparationTest
public import WordHashCommonBackendOwnedFrameReturn
public import WordHashCommonBackendOwnedBranchReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationFinish
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedBranchReturn (prepend branch)

def accepted (width : Nat) (state : State width) : (State width×Option (Frame width))×Nat :=
  let reserved:=WordHashCommonBackendOwnedReservation.run width state
  WordHashCommonBackendOwnedProducer.bind reserved (fun _ current=>WordHashCommonBackendOwnedFrameReturn.enterSome width current)

def acceptedReference {width : Nat} (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Frame width) :=
  let reserved:=WordHashCommonBackendOwnedReservation.reference physical
  match reserved.2 with
  | none => (reserved.1,none)
  | some _ =>
    let entered:=WordHashCommonBackendOwnedCurrentFrameResult.reference .entered reserved.1
    (entered.1,some entered.2)

def acceptedBound : Nat := 213+WordHashCommonBackendOwnedFrameReturn.enterBound+1

def requested (width : Nat) (destination supply limit : Word width) (state : State width) : (State width×Option (Frame width))×Nat :=
  let loaded:=WordHashCommonBackendOwnedPreparationLoad.run width destination supply limit state
  let tested:=WordHashCommonBackendOwnedPreparationTest.run width .same loaded.1
  let tail:=branch tested (accepted width) (fun current=>((current,none),1))
  prepend loaded tail

def requestedReference {width : Nat} (destination supply limit : Word width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Frame width) :=
  let loaded:=WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical
  if WordHashPhysicalPreparation.test loaded.core.store .same then acceptedReference loaded else (loaded,none)

def requestedBound : Nat := 72+(25+max acceptedBound 1+1)

def run (width : Nat) (limit : Word width) (supply selected : Option (Word width)) (state : State width) :
    (State width×Option (Frame width))×Nat :=
  match selected with
  | none => WordHashCommonBackendOwnedFrameReturn.readSome width state
  | some destination => match supply with
    | none => ((state,none),1)
    | some wanted => requested width destination wanted limit state

def reference {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Frame width) :=
  match selected with
  | none => (physical,some (WordHashFlatABI.view physical.core.store).frame)
  | some destination => match supply with
    | none => (physical,none)
    | some wanted => requestedReference destination wanted limit physical

def bound : Nat := max 348 (max 1 requestedBound)

attribute [local irreducible] WordHashCommonBackendOwnedReservation.run WordHashCommonBackendOwnedFrameReturn.enterSome
  WordHashCommonBackendOwnedProducer.bind WordHashCommonBackendOwnedPreparationLoad.run
  WordHashCommonBackendOwnedPreparationTest.run branch

theorem accepted_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (accepted width state).1.1.current.control (acceptedReference physical).1 ∧
    Cache width (accepted width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (accepted width state).1.1 input ∧ (accepted width state).1.2=(acceptedReference physical).2 ∧
    (accepted width state).2≤acceptedBound := by
  have reserved:=WordHashCommonBackendOwnedReservation.run_correct_cost width state input physical h cache owned hword
  have entered:=WordHashCommonBackendOwnedFrameReturn.enter_correct_cost width
    (WordHashCommonBackendOwnedReservation.run width state).1.1 input
    (WordHashCommonBackendOwnedReservation.reference physical).1 reserved.1 reserved.2.1 reserved.2.2.1
  let post : State width→Option (Frame width)→Prop:=fun current output=>
    Rep current.current.control (acceptedReference physical).1 ∧ Cache width current.current.control.bank.bank.backend ∧
    OwnedRep current input ∧ output=(acceptedReference physical).2
  have noPost : (WordHashCommonBackendOwnedReservation.run width state).1.2=none→
      post (WordHashCommonBackendOwnedReservation.run width state).1.1 none := by
    intro choice
    have flag:=reserved.2.2.2.1.symm.trans choice
    have same : acceptedReference physical=((WordHashCommonBackendOwnedReservation.reference physical).1,none) := by
      unfold acceptedReference
      dsimp only
      rw [flag]
    change Rep _ (acceptedReference physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨reserved.1,reserved.2.1,reserved.2.2.1,rfl⟩
  have yesPost : ∀ context,(WordHashCommonBackendOwnedReservation.run width state).1.2=some context→
      post (WordHashCommonBackendOwnedFrameReturn.enterSome width
        (WordHashCommonBackendOwnedReservation.run width state).1.1).1.1
        (WordHashCommonBackendOwnedFrameReturn.enterSome width
          (WordHashCommonBackendOwnedReservation.run width state).1.1).1.2 := by
    intro context choice
    have flag:=reserved.2.2.2.1.symm.trans choice
    have same : acceptedReference physical=
        ((WordHashCommonBackendOwnedCurrentFrameResult.reference .entered
          (WordHashCommonBackendOwnedReservation.reference physical).1).1,
          some (WordHashCommonBackendOwnedCurrentFrameResult.reference .entered
            (WordHashCommonBackendOwnedReservation.reference physical).1).2) := by
      unfold acceptedReference
      dsimp only
      rw [flag]
    change Rep _ (acceptedReference physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨entered.1,entered.2.1,entered.2.2.1,entered.2.2.2.1⟩
  have result:=WordHashCommonBackendOwnedProducer.bind_correct
    (WordHashCommonBackendOwnedReservation.run width state)
    (fun _ current=>WordHashCommonBackendOwnedFrameReturn.enterSome width current)
    post 213 WordHashCommonBackendOwnedFrameReturn.enterBound noPost yesPost reserved.2.2.2.2
    (fun _=>entered.2.2.2.2)
  exact ⟨result.1.1,result.1.2.1,result.1.2.2.1,result.1.2.2.2,result.2⟩

attribute [local irreducible] accepted

theorem requested_correct_cost (width : Nat) (destination supply limit : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (requested width destination supply limit state).1.1.current.control (requestedReference destination supply limit physical).1 ∧
    Cache width (requested width destination supply limit state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (requested width destination supply limit state).1.1 input ∧
    (requested width destination supply limit state).1.2=(requestedReference destination supply limit physical).2 ∧
    (requested width destination supply limit state).2≤requestedBound := by
  let loaded:=WordHashCommonBackendOwnedPreparationLoad.run width destination supply limit state
  let tested:=WordHashCommonBackendOwnedPreparationTest.run width .same loaded.1
  let tail:=branch tested (accepted width) (fun current=>((current,none),1))
  have hl:=WordHashCommonBackendOwnedPreparationLoad.run_correct_cost width destination supply limit state input physical h cache owned hword
  have ht:=WordHashCommonBackendOwnedPreparationTest.run_correct_cost width .same loaded.1 input
    (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) hl.1 hl.2.1 hl.2.2.1
  have hy:=accepted_correct_cost width tested.1.1 input
    (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) ht.1 ht.2.1 ht.2.2.1 hword
  let post : State width→Option (Frame width)→Prop:=fun current output=>
    Rep current.current.control (requestedReference destination supply limit physical).1 ∧
    Cache width current.current.control.bank.bank.backend ∧ OwnedRep current input ∧
    output=(requestedReference destination supply limit physical).2
  have yesPost : tested.1.2=true→post (accepted width tested.1.1).1.1 (accepted width tested.1.1).1.2 := by
    intro choice
    have flag:=ht.2.2.2.1.symm.trans choice
    have same : requestedReference destination supply limit physical=
        acceptedReference (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) := by
      unfold requestedReference
      dsimp only
      rw [flag]
      rfl
    change Rep _ (requestedReference destination supply limit physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩
  have noPost : tested.1.2=false→post tested.1.1 none := by
    intro choice
    have flag:=ht.2.2.2.1.symm.trans choice
    have same : requestedReference destination supply limit physical=
        (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical,none) := by
      unfold requestedReference
      dsimp only
      rw [flag]
      rfl
    change Rep _ (requestedReference destination supply limit physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨ht.1,ht.2.1,ht.2.2.1,rfl⟩
  have result:=WordHashCommonBackendOwnedBranchReturn.branch_correct tested (accepted width)
    (fun current=>((current,none),1)) post 25 acceptedBound 1 yesPost noPost ht.2.2.2.2 hy.2.2.2.2 (Nat.le_refl 1)
  have fields : (requested width destination supply limit state).1=tail.1 ∧
      (requested width destination supply limit state).2=loaded.2+tail.2 :=
    WordHashCommonBackendOwnedBranchReturn.prefix_fields loaded tail
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact result.1.1
  · rw [fields.1];exact result.1.2.1
  · rw [fields.1];exact result.1.2.2.1
  · rw [fields.1];exact result.1.2.2.2
  · rw [fields.2];exact Nat.add_le_add hl.2.2.2 result.2

theorem reference_actual (width : Nat) (limit : Word width) (supply selected : Option (Word width))
    (physical : WordHashPhysicalControl.State width) :
    ((reference limit supply selected physical).1.core,(reference limit supply selected physical).2)=
      WordHashPhysicalPreparation.finish limit supply selected physical.core := by
  cases selected with
  | none => rfl
  | some destination => cases supply with
    | none => rfl
    | some wanted =>
      simp only [reference,requestedReference,acceptedReference,
        WordHashCommonBackendOwnedPreparationLoad.reference,WordHashCommonBackendOwnedPreparationLoad.code,
        WordHashCommonBackendOwnedPreparationCode.reference,
        WordHashCommonBackendOwnedReservation.reference,WordHashCommonBackendOwnedReservationCode.reference,
        WordHashCommonBackendOwnedCurrentFrameResult.reference,WordHashCommonBackendOwnedCurrentFrame.reference,
        WordHashCommonBackendOwnedCurrentFrameInput.context,WordHashCommonBackendOwnedCurrentFrameInput.code,
        WordHashPhysicalPreparation.finish,WordHashPhysicalPreparation.loadInputs,
        WordHashPhysicalPreparation.reserve,WordHashPhysicalPreparation.primitive]
      repeat' first | rfl | (split <;> try simp_all)

theorem run_correct_cost (width : Nat) (limit : Word width) (supply selected : Option (Word width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width limit supply selected state).1.1.current.control (reference limit supply selected physical).1 ∧
    Cache width (run width limit supply selected state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width limit supply selected state).1.1 input ∧
    (run width limit supply selected state).1.2=(reference limit supply selected physical).2 ∧
    (run width limit supply selected state).2≤bound := by
  cases selected with
  | none =>
    have result:=WordHashCommonBackendOwnedFrameReturn.read_correct_cost width state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (Nat.le_max_left _ _)⟩
  | some destination => cases supply with
    | none => exact ⟨h,cache,owned,rfl,Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩
    | some wanted =>
      have result:=requested_correct_cost width destination wanted limit state input physical h cache owned hword
      exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,
        Nat.le_trans result.2.2.2.2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

theorem run_ready (width : Nat) (limit : Word width) (supply selected : Option (Word width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width limit supply selected state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width limit supply selected state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference limit supply selected physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationFinish
