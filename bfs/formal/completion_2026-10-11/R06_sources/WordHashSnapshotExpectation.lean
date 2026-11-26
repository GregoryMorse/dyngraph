import WordHashSnapshotHistory
import WordHashActualBankMean

set_option autoImplicit false

namespace DynamicLexBFS.WordHashSnapshotExpectation
open WordHashLookupPacket WordHashSeedMetadata
open WordHashResizeMode (Edit)

-- This adapter runs the newly composed snapshot-charged history. It does not
-- rerun the previous history and attach an independent desired charge.
def experiment {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) : List (Word width) → Option (WordHashMeasuredHistory.Result width)
  | [] => none
  | initialRaw::draws =>
    (WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))).map
      (fun state=>WordHashSnapshotHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch (edits.zip draws))

def selectedWork {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (world : List (Word width)) : Nat :=
  ((experiment hw limit memory scratch edits world).map (fun out=>out.work)).getD 0

theorem experiment_available {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ out,experiment hw limit memory scratch edits (initialRaw::draws)=some out := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  unfold experiment
  dsimp only
  rw [hi]
  exact ⟨_,rfl⟩

theorem selected_world_bound {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    selectedWork hw limit memory scratch edits world≤13610*edits.length+WordHashActualRawLaw.bankCharge hw limit memory edits world := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
      WordHashSnapshotHistory.initialized_framed_controller hw limit memory initialRaw scratch (edits.zip draws) hl hspace
    unfold selectedWork experiment WordHashActualRawLaw.bankCharge
    dsimp only
    rw [hi]
    simpa only [Option.map_some,Option.getD_some,List.length_zip,hd,Nat.min_self] using hcost

theorem selected_product_bound {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>selectedWork hw limit memory scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(13610*edits.length)+
        FiniteRawProduct.total (2^width) (edits.length+1)
          (fun world=>WordHashActualRawLaw.bankCharge hw limit memory edits (world.map (word width))) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>selectedWork hw limit memory scratch edits (world.map (word width)))
    (fun world=>13610*edits.length+WordHashActualRawLaw.bankCharge hw limit memory edits (world.map (word width)))
    (by
      intro world hs
      exact selected_world_bound hw limit memory scratch edits _
        (by simpa only [List.length_map] using hs.1) hl hspace)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant] at h
  exact h

theorem initialized_selected_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>selectedWork hw limit memory scratch edits (world.map (word width)))≤
        (2^width)^(edits.length+1)*(3292970*edits.length) := by
  have h:=selected_product_bound hw limit memory scratch edits hl hspace
  have hb:=WordHashActualBankMean.initialized_bank_mean hw limit memory edits hl hspace
  calc
    _ ≤ (2^width)^(edits.length+1)*(13610*edits.length)+
        (2^width)^(edits.length+1)*(3279360*edits.length) :=
      Nat.le_trans h (Nat.add_le_add_left hb _)
    _ = _ := by rw [←Nat.mul_add,←Nat.add_mul]

end DynamicLexBFS.WordHashSnapshotExpectation
