module
public import WordHashCommonBackendCPUResumeLeaves

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUResume
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashInteriorUnlinkCost (popCode backCode restoreCode)
open WordHashCommonBackendUnlinkLocal (pop_supported back_supported restore_supported)

def listProfile (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state,
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val).2)

def pairProfile (dataWidth : Nat) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .cursor)) (.saved .next) .equal state,
    WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .cursor)) (.saved .next) .equal state)

def kernelProfile (dataWidth : Nat) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .unlinkWrite) state,
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .unlinkWrite))) state.val).2)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let popped:=listProfile dataWidth base popCode pop_supported state
  let checked:=pairProfile dataWidth popped.1
  if checked.1.2 then
    let returned:=listProfile dataWidth base backCode back_supported checked.1.1
    (returned.1,popped.2+checked.2+returned.2)
  else
    let restored:=listProfile dataWidth base restoreCode restore_supported checked.1.1
    let returned:=kernelProfile dataWidth restored.1
    (returned.1,popped.2+checked.2+restored.2+returned.2)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let popped:=WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state
  let checked:=WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .cursor)) (.saved .next) .equal popped
  if checked.2 then WordHashCommonBackendCPUCoreList.run dataWidth base backCode back_supported checked.1
  else WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .unlinkWrite)
    (WordHashCommonBackendCPUCoreList.run dataWidth base restoreCode restore_supported checked.1)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state := by
  by_cases selected : (WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.packet false .cursor)) (.saved .next) .equal
      (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state)).2=true
  · simp only [profile,listProfile,pairProfile,kernelProfile,run,selected,ite_true]
  · simp only [profile,listProfile,pairProfile,kernelProfile,run,selected,Bool.false_eq_true,ite_false]

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.resume base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (profile dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+6892 := by
  have compose {S V R : Type} (bank : S → V → Prop) (core : V → R → Prop) (cached : V → Prop)
      (pop back restore kernel : S → S × Nat) (guard : S → (S × Bool) × Nat)
      (popRef backRef restoreRef kernelRef : R → R) (selects : R → Bool) (budget : Nat)
      (pop_correct : ∀ state view target,bank state view → core view target → cached view →
        ∃ following,bank (pop state).1 following ∧ core following (popRef target) ∧ cached following ∧ (pop state).2≤1792)
      (guard_correct : ∀ state view target,bank state view → core view target → cached view →
        ∃ following,bank (guard state).1.1 following ∧ core following target ∧ cached following ∧ (guard state).1.2=selects target ∧ (guard state).2≤117)
      (back_correct : ∀ state view target,bank state view → core view target → cached view →
        ∃ following,bank (back state).1 following ∧ core following (backRef target) ∧ cached following ∧ (back state).2≤448)
      (restore_correct : ∀ state view target,bank state view → core view target → cached view →
        ∃ following,bank (restore state).1 following ∧ core following (restoreRef target) ∧ cached following ∧ (restore state).2≤4928)
      (kernel_correct : ∀ state view target,bank state view → core view target → cached view →
        ∃ following,bank (kernel state).1 following ∧ core following (kernelRef target) ∧ cached following ∧ (kernel state).2≤budget+55)
      (state : S) (view : V) (target : R) (represented : bank state view) (original : core view target) (cache : cached view) :
      let popped:=pop state
      let checked:=guard popped.1
      let result:=if checked.1.2 then
        let returned:=back checked.1.1
        (returned.1,popped.2+checked.2+returned.2)
        else let restored:=restore checked.1.1;let returned:=kernel restored.1
          (returned.1,popped.2+checked.2+restored.2+returned.2)
      ∃ following,bank result.1 following ∧
        core following (if selects (popRef target) then backRef (popRef target) else kernelRef (restoreRef (popRef target))) ∧
        cached following ∧ result.2≤budget+6892 := by
    as_aux_lemma =>
      obtain ⟨pv,pb,pc,pk,ph⟩:=pop_correct state view target represented original cache
      obtain ⟨gv,gb,gc,gk,flag,gh⟩:=guard_correct (pop state).1 pv (popRef target) pb pc pk
      dsimp only
      rw [flag]
      cases selected : selects (popRef target) with
      | true =>
        simp only [ite_true]
        obtain ⟨following,b,c,k,h⟩:=back_correct (guard (pop state).1).1.1 gv (popRef target) gb gc gk
        exact ⟨following,b,c,k,by omega⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        obtain ⟨rv,rb,rc,rk,rh⟩:=restore_correct (guard (pop state).1).1.1 gv (popRef target) gb gc gk
        obtain ⟨following,b,c,k,h⟩:=kernel_correct (restore (guard (pop state).1).1.1).1 rv (restoreRef (popRef target)) rb rc rk
        exact ⟨following,b,c,k,by omega⟩
  let cached := fun view : State dataWidth =>Cache dataWidth (backend dataWidth view) ∧ Stable dataWidth logical view
  have lists (source : List WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.codeOnly source)
      (current : Live dataWidth) (view : State dataWidth) (target : WordHashPhysicalStack.State dataWidth)
      (b : Rep dataWidth current.val.core.memory view)
      (c : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (k : cached view) :
      ∃ following,Rep dataWidth (listProfile dataWidth base source supported current).1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalStack.run base.val source target) ∧ cached following ∧
        (listProfile dataWidth base source supported current).2≤448*source.length := by
    obtain ⟨following,fb,fc,fk,fs,h⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base source supported current view target b c k.1
    exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,h⟩
  have guard (current : Live dataWidth) (view : State dataWidth) (target : WordHashPhysicalStack.State dataWidth)
      (b : Rep dataWidth current.val.core.memory view)
      (c : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (k : cached view) :
      ∃ following,Rep dataWidth (pairProfile dataWidth current).1.1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) target ∧ cached following ∧
        (pairProfile dataWidth current).1.2=decide ((target.store.registers (.packet false .cursor)).val=target.saved.next.val) ∧
        (pairProfile dataWidth current).2≤117 := by
    have actual:=WordHashCommonBackendCPUUnlinkLeaves.pair_correct_cost dataWidth (.register (.packet false .cursor)) (.saved .next) current view target b c k.1
    rw [WordHashCommonBackendCPUResumeLeaves.guard_meaning] at actual
    obtain ⟨following,fb,fc,fk,fs,out,h⟩:=actual
    exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,out,h⟩
  have kernel (current : Live dataWidth) (view : State dataWidth) (target : WordHashPhysicalStack.State dataWidth)
      (b : Rep dataWidth current.val.core.memory view)
      (c : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) (k : cached view) :
      ∃ following,Rep dataWidth (kernelProfile dataWidth current).1.val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.kernel base.val .unlinkWrite target) ∧ cached following ∧
        (kernelProfile dataWidth current).2≤WordHashCommonROMNativeCall.allowance+55 := by
    obtain ⟨following,fb,fc,fk,fs,h⟩:=WordHashCommonBackendCPUUnlinkLeaves.kernel_correct_cost dataWidth base .unlinkWrite current view target b c k.1
    exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,h⟩
  have actual:=compose (fun (current : Live dataWidth) view=>Rep dataWidth current.val.core.memory view)
    (fun view target=>WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target) cached
    (listProfile dataWidth base popCode pop_supported) (listProfile dataWidth base backCode back_supported)
    (listProfile dataWidth base restoreCode restore_supported) (kernelProfile dataWidth) (pairProfile dataWidth)
    (WordHashPhysicalStack.run base.val popCode) (WordHashPhysicalStack.run base.val backCode)
    (WordHashPhysicalStack.run base.val restoreCode) (WordHashUnlinkMachine.kernel base.val .unlinkWrite)
    (fun target=>decide ((target.store.registers (.packet false .cursor)).val=target.saved.next.val)) WordHashCommonROMNativeCall.allowance
    (lists popCode pop_supported) guard (lists backCode back_supported) (lists restoreCode restore_supported) kernel
    state logical reference bank core ⟨cache,rfl⟩
  have expected : (if decide (((WordHashPhysicalStack.run base.val popCode reference).store.registers (.packet false .cursor)).val=
      (WordHashPhysicalStack.run base.val popCode reference).saved.next.val) then
      WordHashPhysicalStack.run base.val backCode (WordHashPhysicalStack.run base.val popCode reference)
      else WordHashUnlinkMachine.kernel base.val .unlinkWrite (WordHashPhysicalStack.run base.val restoreCode (WordHashPhysicalStack.run base.val popCode reference)))=
      WordHashUnlinkMachine.resume base.val reference := by
    unfold WordHashUnlinkMachine.resume
    by_cases same : ((WordHashPhysicalStack.run base.val popCode reference).store.registers (.packet false .cursor)).val=
        (WordHashPhysicalStack.run base.val popCode reference).saved.next.val
    · simp only [same,decide_true,ite_true]
    · simp only [same,decide_false,Bool.false_eq_true,ite_false]
  rw [expected] at actual
  obtain ⟨following,b,c,k,h⟩:=actual
  exact ⟨following,b,c,k.1,k.2,h⟩

attribute [local irreducible] profile run

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.resume base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (profile dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+6892 := by
  have actual:=profile_correct_cost dataWidth base state logical reference bank core cache
  rw [erasure] at actual
  exact actual

theorem depth_word (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (run dataWidth base state).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register)=
      state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  obtain ⟨following,b,_,_,stable,_⟩:=correct_cost dataWidth base state logical reference bank core cache
  have before:=bank.bank WordHashCommonBackendCPUDepthFields.register
  have after:=b.bank WordHashCommonBackendCPUDepthFields.register
  rw [WordHashCommonBackendCPUDepthFields.get_depth] at before after
  exact after.trans ((WordHashCommonBackendCPUUnlinkDepthFrame.depth dataWidth logical following stable).trans before.symm)

theorem typed (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (depth : Word dataWidth)
    (initial : WordHashCommonBackendCPUDepthFields.Typed dataWidth state.val depth) :
    WordHashCommonBackendCPUDepthFields.Typed dataWidth (run dataWidth base state).val depth := by
  unfold WordHashCommonBackendCPUDepthFields.Typed at initial ⊢
  rw [depth_word]
  exact initial

end DynamicLexBFS.WordHashCommonBackendCPUResume
