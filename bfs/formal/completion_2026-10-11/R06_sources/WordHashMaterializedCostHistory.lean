import WordHashMaterializedTraceHistory
import WordHashPortHistory
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedCostHistory
open WordHashLookupPacket WordHashFlatControl

-- Annotation only: exact caller boundary profile on each evolving actual state.
def movement {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Nat
  | [] => 0
  | (edit,raw)::rest =>
    let next:=WordHashMaterializedStep.execute limit frame heap scratch edit raw
    (WordHashMaterializedStep.chargedResult limit frame heap scratch edit raw).2+
      movement limit next.frame next.heap scratch rest

theorem movement_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    movement limit frame heap scratch inputs≤486*inputs.length := by
  induction inputs generalizing frame heap with
  | nil => exact Nat.le_refl _
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=WordHashMaterializedStep.boundary_bound limit frame heap scratch edit raw
    have ht:=ih (WordHashMaterializedStep.execute limit frame heap scratch edit raw).frame
      (WordHashMaterializedStep.execute limit frame heap scratch edit raw).heap
    simp only [movement,List.length_cons]
    omega

-- Conservative SELECTED profile, not whole runtime. The baseline ABI charge is
-- retained, so ABI staging/transport can be charged again in the new setup term.
-- This deliberate overlap is an upper bound, not a claim of disjoint phases.
def work {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) : List (Word width) → Nat
  | [] => 0
  | initialRaw::draws =>
    let inputs:=edits.zip draws
    let initialized:=WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)
    WordHashABIResidentHistory.work limit heap frame scratch edits (initialRaw::draws)+
      WordHashMaterializedTraceBank.traceCost (WordHashMaterializedTraceHistory.start limit heap initialRaw frame scratch inputs).2+
      movement limit initialized.active.frame initialized.active.heap scratch inputs+
      WordHashMaterializedHistory.initialCharge limit heap initialRaw frame scratch

theorem actual_runtime_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (WordHashMaterializedTraceHistory.start limit heap initialRaw frame scratch inputs).1=
      WordHashMaterializedHistory.start limit heap initialRaw frame scratch inputs :=
  WordHashMaterializedTraceHistory.start_erasure limit heap initialRaw frame scratch inputs

theorem world_work {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    work limit heap frame scratch edits world≤392+40200*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits world := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    have he : (edits.zip draws).length=edits.length:=by simp only [List.length_zip,hd,Nat.min_self]
    have hb:=WordHashABIResidentHistory.world_work hw limit heap frame scratch edits (initialRaw::draws) hlen hl hspace
    have hp:=WordHashMaterializedTraceHistory.initialized_trace_bound hw limit heap initialRaw frame scratch (edits.zip draws) hl hspace
    have hc:=WordHashMaterializedTraceBank.trace_cost_bound (WordHashMaterializedTraceHistory.start limit heap initialRaw frame scratch (edits.zip draws)).2
    have hm:=movement_bound limit
      (WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)).active.frame
      (WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)).active.heap scratch (edits.zip draws)
    have hi:=WordHashMaterializedHistory.initial_charge_bound limit heap initialRaw frame scratch
    rw [he] at hp hm
    unfold work
    dsimp only
    omega
theorem initialized_mean {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1) (fun world=>work limit heap frame scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(392+3319560*edits.length) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work limit heap frame scratch edits (world.map (word width)))
    (fun world=>392+40200*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits (world.map (word width)))
    (by intro world hs;exact world_work hw limit heap frame scratch edits _ (by simpa only [List.length_map] using hs.1) hl hspace)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant] at h
  have hb:=WordHashActualBankMean.initialized_bank_mean hw limit heap edits hl hspace
  calc
    _ ≤ (2^width)^(edits.length+1)*(392+40200*edits.length)+(2^width)^(edits.length+1)*(3279360*edits.length) :=
      Nat.le_trans h (Nat.add_le_add_left hb _)
    _ = _ := by rw [←Nat.mul_add,Nat.add_assoc,←Nat.add_mul]
end DynamicLexBFS.WordHashMaterializedCostHistory
