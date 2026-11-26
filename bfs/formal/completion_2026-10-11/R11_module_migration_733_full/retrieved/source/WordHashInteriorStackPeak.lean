module
public import WordHashInteriorUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorStackPeak
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState Instruction)

-- Annotation of logical stack words in the actual instruction execution.
-- Shared physical RAM placement and its disjointness are further obligations.
def pushes : Instruction → Nat
  | .push _ => 1
  | _ => 0

def pushCount : List Instruction → Nat
  | [] => 0
  | head::rest => pushes head+pushCount rest

def codePeak {width : Nat} : List Instruction → StackState width → Nat
  | [],state => state.words.length
  | head::rest,state => max state.words.length (codePeak rest (WordHashInteriorUnlinkCost.execute head state))

theorem instruction_words {width : Nat} (instruction : Instruction) (state : StackState width) :
    (WordHashInteriorUnlinkCost.execute instruction state).words.length≤state.words.length+pushes instruction := by
  cases instruction with
  | push source => simp only [WordHashInteriorUnlinkCost.execute,pushes,List.length_cons];omega
  | pop field => cases h : state.words <;> simp [WordHashInteriorUnlinkCost.execute,pushes,h]
  | rememberCursor | write | wordCode | decrementFuel => exact Nat.le_refl _

theorem code_peak_bound {width : Nat} (code : List Instruction) (state : StackState width) :
    codePeak code state≤state.words.length+pushCount code := by
  induction code generalizing state with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have hi:=ih (WordHashInteriorUnlinkCost.execute head state)
    have hs:=instruction_words head state
    simp only [codePeak,pushCount]
    apply Nat.max_le.mpr
    constructor <;> omega

theorem final_le_peak {width : Nat} (code : List Instruction) (state : StackState width) :
    (WordHashInteriorUnlinkCost.run code state).words.length≤codePeak code state := by
  induction code generalizing state with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    exact Nat.le_trans (ih (WordHashInteriorUnlinkCost.execute head state)) (Nat.le_max_right _ _)

def descentPeak {width : Nat} (loaded : StackState width) : Nat :=
  max (codePeak WordHashInteriorUnlinkCost.pushCode loaded)
    (codePeak WordHashInteriorUnlinkCost.moveCode (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.pushCode loaded))

theorem descent_peak_bound {width : Nat} (loaded : StackState width) : descentPeak loaded≤loaded.words.length+4 := by
  have hp:=code_peak_bound WordHashInteriorUnlinkCost.pushCode loaded
  have hm:=code_peak_bound WordHashInteriorUnlinkCost.moveCode
    (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.pushCode loaded)
  have hc : pushCount WordHashInteriorUnlinkCost.pushCode=4 := rfl
  have hz : pushCount WordHashInteriorUnlinkCost.moveCode=0 := rfl
  rw [hc] at hp
  rw [hz,Nat.add_zero] at hm
  have hwords : (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.pushCode loaded).words.length=loaded.words.length+4 := by
    rw [WordHashInteriorUnlinkCost.push_output]
    simp only [List.length_cons]
  rw [hwords] at hm
  exact Nat.max_le.mpr ⟨hp,by omega⟩

def resumeRaw {width : Nat} (tail : StackState width) : StackState width :=
  let popped:=WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode tail
  if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
    WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.backCode popped
  else WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordUnlinkBlocks.writeCode)
    (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode popped)

def resumePeak {width : Nat} (tail : StackState width) : Nat :=
  let popped:=WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode tail
  let later:=if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
    codePeak WordHashInteriorUnlinkCost.backCode popped
  else max (codePeak WordHashInteriorUnlinkCost.restoreCode popped)
    (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordUnlinkBlocks.writeCode)
      (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode popped)).words.length
  max (codePeak WordHashInteriorUnlinkCost.popCode tail) later

theorem resume_peak_bound {width : Nat} (tail : StackState width) : resumePeak tail≤tail.words.length := by
  let popped:=WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode tail
  have hp:=code_peak_bound WordHashInteriorUnlinkCost.popCode tail
  have hf:=final_le_peak WordHashInteriorUnlinkCost.popCode tail
  have hb:=code_peak_bound WordHashInteriorUnlinkCost.backCode popped
  have hr:=code_peak_bound WordHashInteriorUnlinkCost.restoreCode popped
  have he:=final_le_peak WordHashInteriorUnlinkCost.restoreCode popped
  have hpc : pushCount WordHashInteriorUnlinkCost.popCode=0 := rfl
  have hbc : pushCount WordHashInteriorUnlinkCost.backCode=0 := rfl
  have hrc : pushCount WordHashInteriorUnlinkCost.restoreCode=0 := rfl
  rw [hpc,Nat.add_zero] at hp
  rw [hbc,Nat.add_zero] at hb
  rw [hrc,Nat.add_zero] at hr
  unfold resumePeak
  change max (codePeak WordHashInteriorUnlinkCost.popCode tail) (if _ then codePeak WordHashInteriorUnlinkCost.backCode popped else _)≤_
  apply Nat.max_le.mpr
  refine ⟨hp,?_⟩
  split
  · exact Nat.le_trans hb (Nat.le_trans hf hp)
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans hr (Nat.le_trans hf hp)
    · change (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode popped).words.length≤_
      exact Nat.le_trans he (Nat.le_trans hr (Nat.le_trans hf hp))

theorem resume_words {width : Nat} (tail : StackState width) (saved : WordHashInteriorUnlink.Saved width) (suffix : List (Word width))
    (h : tail.words=WordHashInteriorUnlinkCost.encodeSaved saved++suffix) : (resumeRaw tail).words=suffix := by
  have hp:=WordHashInteriorUnlinkCost.pop_output tail saved suffix h
  have keep (popped : StackState width) :
      (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
        WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.backCode popped
      else WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordUnlinkBlocks.writeCode)
        (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode popped)).words=popped.words := by
    split
    · exact WordHashInteriorUnlinkCost.back_words popped
    · exact WordHashInteriorUnlinkCost.restore_words popped
  exact (keep _).trans (congrArg (fun out=>out.words) hp)

def trace {width : Nat} (state : StackState width) : StackState width × Nat :=
  if hz : (WordHashInteriorLookup.fuel state.store).val=0 then (state,state.words.length) else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then (state,state.words.length) else
      let loaded:={state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then (loaded,state.words.length) else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then
          (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordUnlinkBlocks.clearCode) loaded,state.words.length)
        else
          let tail:=trace (WordHashInteriorUnlinkCost.continueLoaded loaded)
          (resumeRaw tail.1,max (descentPeak loaded) (max tail.2 (resumePeak tail.1)))
termination_by (WordHashInteriorLookup.fuel state.store).val
decreasing_by
  change (WordHashInteriorLookup.fuel (WordHashInteriorUnlinkCost.descend state).store).val<(WordHashInteriorLookup.fuel state.store).val
  rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
    word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)]
  omega

theorem trace_erasure {width : Nat} (state : StackState width) : (trace state).1=WordHashInteriorUnlinkCost.unlinkRaw state := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel state.store).val=0
    · rw [trace,WordHashInteriorUnlinkCost.unlinkRaw]
      simp only [hz,dite_true]
    · have hd : (WordHashInteriorLookup.fuel (WordHashInteriorUnlinkCost.descend state).store).val<(WordHashInteriorLookup.fuel state.store).val := by
        rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd (WordHashInteriorUnlinkCost.descend state) rfl
      rw [trace,WordHashInteriorUnlinkCost.unlinkRaw]
      simp only [hz,dite_false]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [hi]
            rfl

theorem trace_stack_bound {width : Nat} (state : StackState width) :
    (trace state).1.words=state.words ∧
      (trace state).2≤state.words.length+4*(WordHashInteriorLookup.fuel state.store).val := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel state.store).val=0
    · rw [trace]
      simp only [hz,dite_true]
      exact ⟨True.intro,by omega⟩
    · have hd : (WordHashInteriorLookup.fuel (WordHashInteriorUnlinkCost.descend state).store).val<(WordHashInteriorLookup.fuel state.store).val := by
        rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd (WordHashInteriorUnlinkCost.descend state) rfl
      let saved:=WordHashInteriorUnlink.save state.store (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store)
      have hw : (trace (WordHashInteriorUnlinkCost.descend state)).1.words=WordHashInteriorUnlinkCost.encodeSaved saved++state.words :=
        hi.1.trans (WordHashInteriorUnlinkCost.descend_words state)
      have hlen : (trace (WordHashInteriorUnlinkCost.descend state)).1.words.length=state.words.length+4 := by
        rw [hw]
        simp only [WordHashInteriorUnlinkCost.encodeSaved,List.length_append,List.length_cons,List.length_nil]
        omega
      have hentered : (WordHashInteriorUnlinkCost.descend state).words.length=state.words.length+4 := by
        rw [WordHashInteriorUnlinkCost.descend_words]
        simp only [WordHashInteriorUnlinkCost.encodeSaved,List.length_append,List.length_cons,List.length_nil]
        omega
      have hfuel : (WordHashInteriorLookup.fuel (WordHashInteriorUnlinkCost.descend state).store).val=(WordHashInteriorLookup.fuel state.store).val-1 := by
        rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)]
      have hp:=descent_peak_bound ({state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store} : StackState width)
      have hr:=resume_peak_bound (trace (WordHashInteriorUnlinkCost.descend state)).1
      have hs:=resume_words (trace (WordHashInteriorUnlinkCost.descend state)).1 saved state.words hw
      rw [hentered,hfuel] at hi
      rw [hlen] at hr
      change descentPeak _≤state.words.length+4 at hp
      rw [trace]
      simp only [hz,dite_false]
      split
      · exact ⟨rfl,by omega⟩
      · split
        · exact ⟨rfl,by omega⟩
        · split
          · exact ⟨rfl,by omega⟩
          · generalize hreturned : trace (WordHashInteriorUnlinkCost.descend state)=returned at hi hw hr hs ⊢
            exact ⟨hs,Nat.max_le.mpr ⟨by exact Nat.le_trans hp (by omega),Nat.max_le.mpr ⟨by omega,by omega⟩⟩⟩

end DynamicLexBFS.WordHashInteriorStackPeak
