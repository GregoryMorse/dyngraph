module
public import WordHashActualRawLaw

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualCallSkeleton
open WordHashLookupPacket WordHashSeedMetadata WordHashArenaEpoch
open WordHashResizeMode (Edit)
open WordHashWordCallEpochHistory (Entry Matched history)
open WordHashWordCallContext (Related)
open WordHashWordEpochHistory (initialNames)

def pairInputs {width : Nat} (edits : List (Edit width)) (left right : List (Word width)) :
    List (WordHashSeedProducerHistory.PairedInput width) :=
  (edits.zip (left.zip right)).map (fun input=>(input.1,input.2.1,input.2.2))

theorem paired_words {width : Nat} (edits : List (Edit width)) (left right : List (Word width))
    (hl : left.length=edits.length) (hr : right.length=edits.length) :
    WordHashSeedProducerHistory.leftWords (pairInputs edits left right)=edits.zip left ∧
      WordHashSeedProducerHistory.rightWords (pairInputs edits left right)=edits.zip right := by
  induction edits generalizing left right with
  | nil => cases left <;> cases right <;> simp_all [pairInputs,WordHashSeedProducerHistory.leftWords,WordHashSeedProducerHistory.rightWords]
  | cons edit rest ih =>
    cases left with
    | nil => simp only [List.length_nil,List.length_cons] at hl;omega
    | cons lr ls => cases right with
      | nil => simp only [List.length_nil,List.length_cons] at hr;omega
      | cons rr rs =>
        have hh:=ih ls rs (by simp only [List.length_cons] at hl;omega) (by simp only [List.length_cons] at hr;omega)
        simpa only [pairInputs,WordHashSeedProducerHistory.leftWords,WordHashSeedProducerHistory.rightWords,
          List.zip_cons_cons,List.map_cons] using And.intro (congrArg (fun tail=>(edit,lr)::tail) hh.1)
            (congrArg (fun tail=>(edit,rr)::tail) hh.2)

def requests {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (initialRaw : Word width) (edits : List (Edit width)) (draws : List (Word width)) :=
  WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state
    (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) (edits.zip draws))

def entries {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (initialRaw : Word width) (edits : List (Edit width)) (draws : List (Word width)) : List (Entry width) :=
  history limit 1 state initialNames (requests hw limit state initialRaw edits draws)

theorem entries_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (initialRaw : Word width) (edits : List (Edit width)) (draws : List (Word width)) :
    (entries hw limit state initialRaw edits draws).map Prod.snd=
      WordHashWordControllerCalls.historyCalls limit state (requests hw limit state initialRaw edits draws) :=
  WordHashWordCallEpochHistory.history_projection limit 1 state initialNames _

theorem initialized_matched {width : Nat} (hw : 0<width) (limit : Word width)
    (lm rm : Word width → Word width) (li ri : Word width) (edits : List (Edit width))
    (left right : List (Word width)) (hl : left.length=edits.length) (hr : right.length=edits.length)
    (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ ls rs,WordHashArenaInitialized.initial limit.val lm (WordHashSeededRequest.initialHash (sample hw li))=some ls ∧
      WordHashArenaInitialized.initial limit.val rm (WordHashSeededRequest.initialHash (sample hw ri))=some rs ∧
      Matched (entries hw limit ls li edits left) (entries hw limit rs ri edits right) := by
  obtain ⟨ls,rs,hli,hri,htl,htr,hm,hbl,hbr,hcl,hcr,hnl,hnr⟩:=
    WordHashSeedProducerHistory.initialized_automatic_paired hw limit lm rm li ri (pairInputs edits left right) hlimit hspace
  have hp:=paired_words edits left right hl hr
  rw [hp.1] at htl
  rw [hp.2] at htr
  have le:=WordHashSeededHistory.paired_encodings
    (WordHashSeedProducerHistory.pairTrace hw limit ls rs (initialMeta hw (sample hw li)) (initialMeta hw (sample hw ri))
      (pairInputs edits left right))
  rw [htl] at le
  rw [htr] at le
  have lfixed:=WordHashSeedFixed.trace_projection hw limit ls (WordHashSeedFixed.initialFixed hw (sample hw li)) (edits.zip left)
  have rfixed:=WordHashSeedFixed.trace_projection hw limit rs (WordHashSeedFixed.initialFixed hw (sample hw ri)) (edits.zip right)
  rw [WordHashSeedFixed.read_initial] at lfixed rfixed
  rw [←le.1,←le.2,←lfixed,←rfixed] at hm
  exact ⟨ls,rs,hli,hri,hm⟩

abbrev Observation (width : Nat) := Nat × Bool × Nat × Nat × Word width × WordHashWordBankCalls.Operation width

def observe {width : Nat} (entry : Entry width) : Observation width :=
  (entry.1,entry.2.lane,entry.2.start,entry.2.cap,entry.2.key,entry.2.operation)

theorem matched_observations {width : Nat} (left right : List (Entry width)) (hm : Matched left right) :
    left.map observe=right.map observe := by
  induction hm with
  | nil => rfl
  | cons epoch inputs tail ih =>
    simp only [List.map_cons,observe,epoch,inputs.1,inputs.2.1,inputs.2.2.1,inputs.2.2.2.1,inputs.2.2.2.2.1,ih]

theorem matched_length {width : Nat} (left right : List (Entry width)) (hm : Matched left right) : left.length=right.length := by
  have h:=congrArg List.length (matched_observations left right hm)
  simpa only [List.length_map] using h

theorem matched_index {width : Nat} (left right : List (Entry width)) (hm : Matched left right)
    (index : Nat) (hi : index<left.length) :
    ∃ l r,left[index]?=some l ∧ right[index]?=some r ∧ l.1=r.1 ∧ Related l.2 r.2 := by
  induction hm generalizing index with
  | nil => simp only [List.length_nil] at hi;omega
  | cons epoch inputs tail ih =>
    cases index with
    | zero => exact ⟨_,_,rfl,rfl,epoch,inputs⟩
    | succ index =>
      obtain ⟨l,r,hl,hr,he,hrel⟩:=ih index (by simp only [List.length_cons] at hi;omega)
      exact ⟨l,r,hl,hr,he,hrel⟩

theorem initialized_skeleton {width : Nat} (hw : 0<width) (limit : Word width)
    (lm rm : Word width → Word width) (li ri : Word width) (edits : List (Edit width))
    (left right : List (Word width)) (hl : left.length=edits.length) (hr : right.length=edits.length)
    (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ ls rs,WordHashArenaInitialized.initial limit.val lm (WordHashSeededRequest.initialHash (sample hw li))=some ls ∧
      WordHashArenaInitialized.initial limit.val rm (WordHashSeededRequest.initialHash (sample hw ri))=some rs ∧
      (entries hw limit ls li edits left).map observe=(entries hw limit rs ri edits right).map observe ∧
      ∀ index,index<(entries hw limit ls li edits left).length →
        ∃ l r,(entries hw limit ls li edits left)[index]?=some l ∧ (entries hw limit rs ri edits right)[index]?=some r ∧
          l.1=r.1 ∧ Related l.2 r.2 := by
  obtain ⟨ls,rs,hli,hri,hm⟩:=initialized_matched hw limit lm rm li ri edits left right hl hr hlimit hspace
  exact ⟨ls,rs,hli,hri,matched_observations _ _ hm,fun index hi=>matched_index _ _ hm index hi⟩

end DynamicLexBFS.WordHashActualCallSkeleton
