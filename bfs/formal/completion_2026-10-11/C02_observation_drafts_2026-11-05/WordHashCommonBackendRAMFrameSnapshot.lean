module
public import WordHashCommonBackendRAMWordCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMFrameSnapshot
open WordHashLookupPacket (word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonBackendRAMOutputMachine (State Registers embedFrame)
open WordHashCommonBackendRAMOutputProgram (Code run profile)
open WordHashFrameReadProgram (Field put)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUFrameRead (source)
open WordHashCommonBackendOwnedFrameRead (zeroFrame)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUWordRead.charge
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def initializeFields (dataWidth : Nat) : List Field→Code dataWidth→Code dataWidth
  | [],next => next
  | field::rest,next => .atom (.literal field (word _ 0)) (initializeFields dataWidth rest next)

def initialized (dataWidth : Nat) (state : State dataWidth) : State dataWidth :=
  {state with output:={state.output with frame:=zeroFrame (width (layout dataWidth budget))}}

def fieldsCode (dataWidth : Nat) : List Field→Code dataWidth
  | [] => .stop true
  | field::rest => WordHashCommonBackendRAMWordCapture.code dataWidth (source field) field (fieldsCode dataWidth rest)

def code (dataWidth : Nat) : Code dataWidth :=
  initializeFields dataWidth WordHashCallerIR.fields (fieldsCode dataWidth WordHashCallerIR.fields)

theorem initialize_profile (dataWidth : Nat) (next : Code dataWidth) (state : State dataWidth) :
    profile (initializeFields dataWidth WordHashCallerIR.fields next) state=
      let tail:=profile next (initialized dataWidth state)
      (tail.1,15+tail.2) := by
  simp only [initializeFields,WordHashCallerIR.fields,profile,
    WordHashCommonBackendRAMOutputMachine.atom,initialized,zeroFrame,put]
  apply Prod.ext
  · rfl
  · omega

theorem initialize_run (dataWidth : Nat) (next : Code dataWidth) (state : State dataWidth) :
    run (initializeFields dataWidth WordHashCallerIR.fields next) state=run next (initialized dataWidth state) := by
  have first:=congrArg Prod.fst (initialize_profile dataWidth next state)
  exact (WordHashCommonBackendRAMOutputProgram.erasure dataWidth _ state).symm.trans
    (first.trans (WordHashCommonBackendRAMOutputProgram.erasure dataWidth next (initialized dataWidth state)))

theorem zero_embed (dataWidth : Nat) : embedFrame dataWidth (zeroFrame dataWidth)=
    zeroFrame (width (layout dataWidth budget)) := by
  simp only [embedFrame,WordHashCommonBackendRAMOutputMachine.mapFrame,zeroFrame,
    WordHashCommonWord.embed_word,WordHashLookupPacket.word,Nat.zero_mod]

theorem fields_run (dataWidth : Nat) (fields : List Field) (initial : WordHashFlatControl.Frame dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : registers.frame=embedFrame dataWidth initial) :
    (run (fieldsCode dataWidth fields) ⟨state.val,registers⟩).1.cpu=
      (WordHashCommonBackendCPUReadFields.run dataWidth source put fields initial state valid).1.val ∧
    (run (fieldsCode dataWidth fields) ⟨state.val,registers⟩).1.output.frame=embedFrame dataWidth
      (WordHashCommonBackendCPUReadFields.run dataWidth source put fields initial state valid).2 ∧
    (run (fieldsCode dataWidth fields) ⟨state.val,registers⟩).2=true := by
  induction fields generalizing initial state registers with
  | nil => exact ⟨rfl,encoded,rfl⟩
  | cons field rest ih =>
    have tail:=ih (put initial field (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).2)
      (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1
      (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid)
      (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output
      (WordHashCommonBackendRAMWordCapture.reference_frame dataWidth (source field) field state valid registers initial encoded)
    have packed : WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers=
        ⟨(WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1.val,
          (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output⟩ := by
      rfl
    rw [fieldsCode,WordHashCommonBackendRAMWordCapture.step_run dataWidth (source field) field _ state valid registers,
      packed]
    simpa only [WordHashCommonBackendCPUReadFields.run] using tail

theorem fields_cost (dataWidth : Nat) (fields : List Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (profile (fieldsCode dataWidth fields) ⟨state.val,registers⟩).2≤44*fields.length+1 := by
  induction fields generalizing state registers with
  | nil => exact Nat.le_refl 1
  | cons field rest ih =>
    have tail:=ih (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1
      (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid)
      (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output
    have one:=WordHashCommonBackendRAMWordCapture.source_bound dataWidth (source field) state valid
    have packed : WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers=
        ⟨(WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1.val,
          (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output⟩ := by
      rfl
    have scalar (first later n : Nat) (hf : first≤40) (hl : later≤44*n+1) : first+4+later≤44*(n+1)+1 := by omega
    rw [fieldsCode,WordHashCommonBackendRAMWordCapture.step_profile dataWidth (source field) field _ state valid registers,
      packed]
    exact scalar _ _ rest.length one tail

theorem run_refines (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    (run (code dataWidth) ⟨state.val,registers⟩).1.cpu=(WordHashCommonBackendCPUFrameRead.run dataWidth state valid).1.val ∧
    (run (code dataWidth) ⟨state.val,registers⟩).1.output.frame=embedFrame dataWidth
      (WordHashCommonBackendCPUFrameRead.run dataWidth state valid).2 ∧
    (run (code dataWidth) ⟨state.val,registers⟩).2=true := by
  have tail:=fields_run dataWidth WordHashCallerIR.fields (zeroFrame dataWidth) state valid
    ⟨zeroFrame (width (layout dataWidth budget)),registers.address,registers.mask⟩ (zero_embed dataWidth).symm
  simpa only [code,initialize_run,initialized,WordHashCommonBackendCPUFrameRead.run] using tail

theorem cost_bound (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) : (profile (code dataWidth) ⟨state.val,registers⟩).2≤676 := by
  have tail:=fields_cost dataWidth WordHashCallerIR.fields state valid
    ⟨zeroFrame (width (layout dataWidth budget)),registers.address,registers.mask⟩
  have scalar (later : Nat) (bound : later≤44*15+1) : 15+later≤676 := by omega
  have count : WordHashCallerIR.fields.length=15 := by rfl
  rw [count] at tail
  simpa only [code,initialize_profile,initialized] using scalar _ tail

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
    (input : WordHashCallerIngress.Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : WordHashCommonBackendCPUInstructions.Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendCPUFields.backend dataWidth view))
    (owned : WordHashCommonBackendOwnedCaller.OwnedRep view input) :
    (run (code dataWidth) ⟨state.val,registers⟩).1.cpu=(WordHashCommonBackendCPUFrameRead.run dataWidth state valid).1.val ∧
    (run (code dataWidth) ⟨state.val,registers⟩).1.output.frame=embedFrame dataWidth (WordHashFlatABI.view physical.core.store).frame ∧
    (run (code dataWidth) ⟨state.val,registers⟩).2=true ∧
    (profile (code dataWidth) ⟨state.val,registers⟩).2≤676 := by
  have actual:=run_refines dataWidth state valid registers
  have old:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth state valid view input physical bank control cache owned
  exact ⟨actual.1,actual.2.1.trans (congrArg (embedFrame dataWidth) old.2.1),actual.2.2,
    cost_bound dataWidth state valid registers⟩

end DynamicLexBFS.WordHashCommonBackendRAMFrameSnapshot
