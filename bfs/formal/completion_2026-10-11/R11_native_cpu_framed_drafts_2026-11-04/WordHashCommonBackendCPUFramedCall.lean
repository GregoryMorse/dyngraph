module
public import WordHashCommonBackendCPUStackLists
public import WordHashCommonBackendCPUCallbackStack
public import WordHashCommonBackendFramedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFramedCall
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUCallbackContinuation (logicalAfter)
open WordHashPhysicalStack (codeOnly)

def sourceProgram (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (before after : List WordHashInteriorUnlinkCost.Instruction) (hb : codeOnly before) (ha : codeOnly after) :
    WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (WordHashCommonBackendStackLists.compile dataWidth base before hb)
    (.sequence (.callback entry) (WordHashCommonBackendStackLists.compile dataWidth base after ha))

def reference (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (before after : List WordHashInteriorUnlinkCost.Instruction) (original : WordHashStackPrimitive.Machine dataWidth) :
    WordHashStackPrimitive.Machine dataWidth :=
  let saved:=WordHashCommonBackendStackLists.reference base before original
  let called:={saved with core:={saved.core with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) saved.core.store).1}}
  WordHashCommonBackendStackLists.reference base after called

def after (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (before following : List WordHashInteriorUnlinkCost.Instruction) (hb : codeOnly before) (ha : codeOnly following)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendOwnedCaller.State dataWidth :=
  let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendStackLists.compile dataWidth base before hb)) physical
  let firstLogical:=lift dataWidth logical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackLists.compile dataWidth base before hb) (backend dataWidth logical)).1
  let calledLogical:=logicalAfter dataWidth entry first.1 firstLogical
  lift dataWidth calledLogical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackLists.compile dataWidth base following ha) (backend dataWidth calledLogical)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem program_identity (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry) :
    sourceProgram dataWidth base entry (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)
      (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations)
      (WordHashPhysicalStack.save_only _) (WordHashPhysicalStack.restore_only _)=
      WordHashCommonBackendFramedCall.program dataWidth base entry := rfl

theorem ready (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (before following : List WordHashInteriorUnlinkCost.Instruction) (hb : codeOnly before) (ha : codeOnly following)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (originalReference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) originalReference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=after dataWidth base entry before following hb ha physical logical
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (sourceProgram dataWidth base entry before following hb ha)) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next)
      (reference dataWidth base entry before following originalReference) ∧
    Cache dataWidth (backend dataWidth next) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (sourceProgram dataWidth base entry before following hb ha)) physical).2≤
      448*(before.length+following.length)+WordHashCommonROMNativeCall.allowance+55 := by
  have triple (a b c : WordHashCommonBackendMachine.Program dataWidth)
      (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.sequence a (.sequence b c))) state=
        let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile a) state
        let second:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile b) first.1
        let third:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile c) second.1
        (third.1,first.2+(second.2+third.2)) := by rfl
  let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendStackLists.compile dataWidth base before hb)) physical
  let firstLogical:=lift dataWidth logical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackLists.compile dataWidth base before hb) (backend dataWidth logical)).1
  let firstReference:=WordHashCommonBackendStackLists.reference base before originalReference
  have saved:=WordHashCommonBackendCPUStackLists.ready dataWidth base before hb physical logical represented originalReference original cache
  have called:=WordHashCommonBackendCPUCallbackStack.ready dataWidth entry first.1 firstLogical saved.1 firstReference saved.2.1 saved.2.2.1
  let second:=WordHashCommonBackendCPUCallback.run dataWidth entry first.1
  let secondLogical:=logicalAfter dataWidth entry first.1 firstLogical
  let secondReference:={firstReference with core:={firstReference.core with store:=
    (WordHashCommonSource.reference (WordHashCommonFamily.source entry) firstReference.core.store).1}}
  have restored:=WordHashCommonBackendCPUStackLists.ready dataWidth base following ha second.1 secondLogical
    called.1 secondReference called.2.1 called.2.2.1
  have executed : WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (sourceProgram dataWidth base entry before following hb ha)) physical=
      ((WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendStackLists.compile dataWidth base following ha)) second.1).1,
       first.2+(second.2+(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendStackLists.compile dataWidth base following ha)) second.1).2)) :=
    triple (WordHashCommonBackendStackLists.compile dataWidth base before hb) (.callback entry)
      (WordHashCommonBackendStackLists.compile dataWidth base following ha) physical
  rw [executed]
  refine ⟨restored.1,restored.2.1,restored.2.2.1,?_⟩
  have bound:=Nat.add_le_add saved.2.2.2 (Nat.add_le_add called.2.2.2 restored.2.2.2)
  have rearrange (a b c : Nat) : 448*a+(c+55+448*b)=448*(a+b)+c+55 := by omega
  exact Nat.le_trans bound (Nat.le_of_eq (rearrange before.length following.length WordHashCommonROMNativeCall.allowance))

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (before following : List WordHashInteriorUnlinkCost.Instruction) (hb : codeOnly before) (ha : codeOnly following)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (originalReference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) originalReference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (sourceProgram dataWidth base entry before following hb ha)) physical).1.core.memory
      (reference dataWidth base entry before following originalReference) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (sourceProgram dataWidth base entry before following hb ha)) physical).2≤
      448*(before.length+following.length)+WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=ready dataWidth base entry before following hb ha physical logical represented originalReference original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (after dataWidth base entry before following hb ha physical logical) actual.1 _ actual.2.1,actual.2.2.2⟩

theorem framed_reference (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (originalReference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) originalReference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendFramedCall.program dataWidth base entry)) physical).1.core.memory
      (WordHashCommonBackendFramedCall.reference base entry originalReference) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendFramedCall.program dataWidth base entry)) physical).2≤WordHashCommonROMNativeCall.allowance+106231 := by
  have actual:=stored_reference dataWidth base entry _ _ (WordHashPhysicalStack.save_only WordHashCallerLayout.locations)
    (WordHashPhysicalStack.restore_only WordHashCallerLayout.locations) physical logical represented originalReference original cache
  rw [program_identity] at actual
  refine ⟨actual.1,?_⟩
  have scalar : 448*((WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations).length+
      (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations).length)+WordHashCommonROMNativeCall.allowance+55≤
      WordHashCommonROMNativeCall.allowance+106231 := by
    rw [WordHashCommonBackendStackLists.save_length,WordHashCommonBackendStackLists.restore_length,WordHashCallerLayout.location_count]
    omega
  exact Nat.le_trans actual.2 scalar

theorem installed_reference (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (originalReference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) originalReference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendFramedCall.program dataWidth base entry)) initial).1.core.memory
      (WordHashCommonBackendFramedCall.reference base entry originalReference) ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendFramedCall.program dataWidth base entry)) initial).2≤WordHashCommonROMNativeCall.allowance+106316 := by
  have initialized (source : WordHashCommonBackendMachine.Program dataWidth)
      (result : WordHashStackPrimitive.Machine dataWidth) (executionBudget totalBudget : Nat)
      (correct : ∀ state : WordHashCommonMetadataMachine.State (layout dataWidth budget),
        Rep dataWidth state.core.memory logical →
        WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute
          (WordHashCommonBackendCPUTarget.compile source) state).1.core.memory result ∧
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) state).2≤executionBudget)
      (room : 85+executionBudget≤totalBudget) :
      let initial:={hardware with core:={hardware.core with memory:=
        (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
      WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute
        (WordHashCommonBackendCPUTarget.compile source) initial).1.core.memory result ∧
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) initial).2≤totalBudget := by
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    have actual:=correct initial (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical)
    constructor
    · exact actual.1
    · change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) initial).2≤totalBudget
      rw [WordHashCommonBackendCPUStorage.install_count]
      exact Nat.le_trans (Nat.add_le_add_left actual.2 85) room
  have arithmetic (limit : Nat) : 85+(limit+106231)≤limit+106316 := by omega
  exact initialized (WordHashCommonBackendFramedCall.program dataWidth base entry)
    (WordHashCommonBackendFramedCall.reference base entry originalReference)
    (WordHashCommonROMNativeCall.allowance+106231) (WordHashCommonROMNativeCall.allowance+106316)
    (fun state represented=>framed_reference dataWidth base entry state logical represented originalReference original cache)
    (arithmetic WordHashCommonROMNativeCall.allowance)

end DynamicLexBFS.WordHashCommonBackendCPUFramedCall
