import WordHashPortStep
import WordHashCallerHistory
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPortHistory
open WordHashLookupPacket WordHashFlatControl
open WordHashPortBank (Call)
abbrev Result (width : Nat) := WordHashCallerHistory.Result width × List (Call width)
def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => (⟨frame,heap⟩,[])
  | (edit,raw)::rest =>
    let next:=WordHashPortStep.execute limit frame heap scratch edit raw
    let tail:=run limit next.1.frame next.1.heap scratch rest
    (tail.1,next.2++tail.2)
theorem run_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (run limit frame heap scratch inputs).1=WordHashCallerHistory.run limit frame heap scratch inputs := by
  induction inputs generalizing frame heap with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [run,WordHashCallerHistory.run,WordHashPortStep.execute_erasure,ih]
theorem run_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (run limit frame heap scratch inputs).2.length≤2*(WordHashABIResidentHistory.run limit frame heap scratch inputs).hashes := by
  induction inputs generalizing frame heap with
  | nil => change 0≤0;omega
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=WordHashPortStep.execute_trace_bound limit frame heap scratch edit raw
    have ht:=ih (WordHashPortStep.execute limit frame heap scratch edit raw).1.frame
      (WordHashPortStep.execute limit frame heap scratch edit raw).1.heap
    simp only [run,WordHashABIResidentHistory.run,List.length_append]
    simp only [WordHashPortStep.execute_erasure,WordHashCallerStep.execute_equal,
      WordHashErasedResidentStep.execute_erasure,WordHashErasedResidentCore.projection] at ht ⊢
    omega
def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  let initialized:=WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)
  run limit initialized.active.frame initialized.active.heap scratch inputs
theorem start_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (start limit heap initialRaw frame scratch inputs).1=WordHashCallerHistory.start limit heap initialRaw frame scratch inputs := by
  simp only [start,WordHashCallerHistory.start,run_erasure]
theorem start_trace_bound {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (start limit heap initialRaw frame scratch inputs).2.length≤2*(WordHashABIResidentHistory.start limit heap initialRaw frame scratch inputs).hashes := by
  have h:=run_trace_bound limit
    (WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)).active.frame
    (WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)).active.heap scratch inputs
  simp only [start,WordHashABIResidentHistory.start,WordHashCallerIR.return_output,WordHashCallerHistory.initialPorts,
    WordHashCallerSetup.initial,WordHashABICallSetup.initial,WordHashErasedHistory.initialize_erasure] at h ⊢
  exact h
theorem initialized_trace_bound {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    (start limit heap initialRaw frame scratch inputs).2.length≤80*inputs.length := by
  obtain ⟨state,hi,hr⟩:=WordHashABIResidentHistory.initialized_refinement hw limit heap initialRaw frame scratch inputs hl hspace
  obtain ⟨other,hi',_hstate,_hfixed,_hrep,hh,_hcost⟩:=
    WordHashABISemanticHistory.initialized_framed_controller hw limit heap initialRaw scratch inputs hl hspace
  have hs : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  dsimp only at hr hh
  have h:=start_trace_bound limit heap initialRaw frame scratch inputs
  rw [hr.2.2.1] at h
  omega
-- Extended SELECTED interpretation: baseline selected work plus actual bank
-- source-port IR surcharge, chosen caller-transport phases and initial transfer.
-- Remaining interface materialization/interior calls are excluded, not assumed.
def work {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) : List (Word width) → Nat
  | [] => 0
  | initialRaw::draws =>
    let inputs:=edits.zip draws
    let initialized:=WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)
    WordHashABIResidentHistory.work limit heap frame scratch edits (initialRaw::draws)+
      WordHashPortBank.traceCost (start limit heap initialRaw frame scratch inputs).2+
      WordHashCallerHistory.movement limit initialized.active.frame initialized.active.heap scratch inputs+
      (WordHashCallerIR.charged WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)).2
theorem world_work {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    work limit heap frame scratch edits world≤108+12956*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits world := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    have he : (edits.zip draws).length=edits.length:=by simp only [List.length_zip,hd,Nat.min_self]
    have hb:=WordHashABIResidentHistory.world_work hw limit heap frame scratch edits (initialRaw::draws) hlen hl hspace
    have hp:=initialized_trace_bound hw limit heap initialRaw frame scratch (edits.zip draws) hl hspace
    have hm:=WordHashCallerHistory.movement_bound limit
      (WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)).active.frame
      (WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch)).active.heap scratch (edits.zip draws)
    have hi:=WordHashCallerHistory.initial_transfer_bound limit heap initialRaw frame scratch
    rw [he] at hp hm
    unfold work
    dsimp only
    rw [WordHashPortBank.trace_cost_eq]
    omega
theorem initialized_mean {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1) (fun world=>work limit heap frame scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(108+3292316*edits.length) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work limit heap frame scratch edits (world.map (word width)))
    (fun world=>108+12956*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits (world.map (word width)))
    (by intro world hs;exact world_work hw limit heap frame scratch edits _ (by simpa only [List.length_map] using hs.1) hl hspace)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant] at h
  have hb:=WordHashActualBankMean.initialized_bank_mean hw limit heap edits hl hspace
  calc
    _ ≤ (2^width)^(edits.length+1)*(108+12956*edits.length)+(2^width)^(edits.length+1)*(3279360*edits.length) :=
      Nat.le_trans h (Nat.add_le_add_left hb _)
    _ = _ := by rw [←Nat.mul_add,Nat.add_assoc,←Nat.add_mul]
end DynamicLexBFS.WordHashPortHistory
