module
public import WordHashCommonBackendCPUInitializedProfile
public import WordHashCommonBackendCPUCostedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUResidentProfile
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUHistoryBudget (Trace)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonBackendCPUInitializedProfile.run WordHashCommonBackendCPUInitializeFull.run
  WordHashCommonBackendCPUInitializeFull.bound WordHashCommonBackendCPUCostedStart.construct

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth) :=
  let input:=WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw
  let physical:=WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap
  let tail:=WordHashCommonBackendCPUInitializedProfile.run dataWidth base limit frame scratch draw inputs
    (WordHashCommonBackendCPUCostedStart.construct dataWidth input physical) (WordHashCommonBackendCPUCostedStart.valid dataWidth input physical) hword
  (tail.1,WordHashCommonBackendCPUCostedStart.charge dataWidth input physical+tail.2)

def Report (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth))
    (actual : (WordHashCommonBackendCPULookupRound.Live dataWidth × Frame dataWidth) × Nat) : Prop :=
  let input:=WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw
  let physical:=WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap
  let initialized:=WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw
    (WordHashCommonBackendCPUCostedStart.construct dataWidth input physical) (WordHashCommonBackendCPUCostedStart.valid dataWidth input physical)
  let reference:=(WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1
  ∃ (output : WordHashCallerIngress.Input dataWidth) (last : WordHashPhysicalControl.State dataWidth) (budgets : List Nat),
    Result dataWidth actual.1.1 output last ∧ Trace dataWidth base limit scratch initialized.2 reference inputs last actual.1.2 budgets ∧
    budgets.length=inputs.length ∧
    actual.2≤5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752+WordHashCommonBackendCPUInitializeFull.bound+budgets.sum

theorem erasure (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth) :
    (run dataWidth base limit frame heap scratch draw inputs hword).1=
      WordHashCommonBackendCPUCostedHistory.run dataWidth base limit frame heap scratch draw inputs hword := by
  simp only [run,WordHashCommonBackendCPUInitializedProfile.erasure,WordHashCommonBackendCPUCostedHistory.run]

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth) :
    Report dataWidth base limit frame heap scratch draw inputs (run dataWidth base limit frame heap scratch draw inputs hword) := by
  let input:=WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw
  let physical:=WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap
  obtain ⟨view,b,c,k,o⟩:=WordHashCommonBackendCPUCostedStart.result dataWidth input physical
  obtain ⟨output,last,budgets,result,trace,cost⟩:=WordHashCommonBackendCPUInitializedProfile.correct_cost dataWidth base limit frame scratch draw inputs
    (WordHashCommonBackendCPUCostedStart.construct dataWidth input physical) (WordHashCommonBackendCPUCostedStart.valid dataWidth input physical) hword
    view input physical b c k o
  refine ⟨output,last,budgets,result,trace,WordHashCommonBackendCPUHistoryBudget.trace_length dataWidth base limit scratch _ _ inputs last _ budgets trace,?_⟩
  have counted:=WordHashCommonBackendCPUCostedStart.charge_exact dataWidth input physical
  have total:=Nat.add_le_add_left cost (WordHashCommonBackendCPUCostedStart.charge dataWidth input physical)
  have endpoint : WordHashCommonBackendCPUCostedStart.charge dataWidth input physical+
      (WordHashCommonBackendCPUInitializeFull.bound+budgets.sum)=
      5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752+WordHashCommonBackendCPUInitializeFull.bound+budgets.sum := by
    rw [counted]
    exact (Nat.add_assoc _ _ _).symm
  rw [endpoint] at total
  exact total

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val) (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    (∃ (output : WordHashCallerIngress.Input dataWidth) (last : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1.1 output last ∧ last.core.sp=base ∧ actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→last.core.store.heap a=expected.heap a) ∧
      Report dataWidth base limit frame heap scratch draw inputs actual := by
  refine ⟨?_,correct_cost dataWidth base limit frame heap scratch draw inputs hword⟩
  rw [erasure]
  exact (WordHashCommonBackendCPUCostedHistory.run_refines dataWidth base capacity limit draw frame heap scratch inputs hword layout limitSize space).1

end DynamicLexBFS.WordHashCommonBackendCPUResidentProfile
