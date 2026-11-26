module
public import WordHashInteriorPorts

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorLookup
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)
-- Loop fuel is an actual finite word in the unused third argument slot.
def fuel {width : Nat} (state : Store width) : Word width := state.registers (.argument .initialized)

def step {width : Nat} (state : Store width) : Store width :=
  WordHashFlatCaller.write (WordHashInteriorStore.run WordHashWordPacketStep.code state)
    (.argument .initialized) (word width ((fuel state).val-1))

theorem step_fuel {width : Nat} (state : Store width) : fuel (step state)=word width ((fuel state).val-1) := rfl

theorem step_machine {width : Nat} (state : Store width) :
    machine (step state)=WordHashErasedWordProgram.run (context state) WordHashWordPacketStep.code (machine state) := by
  rw [step,WordHashInteriorStore.machine_write_argument,WordHashInteriorStore.machine_run]

theorem step_context {width : Nat} (state : Store width) : context (step state)=context state := by
  rw [step,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.context_run]

def lookup {width : Nat} (state : Store width) : Store width :=
  if _hz : (fuel state).val=0 then state else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state then lookup (step state) else state
termination_by (fuel state).val
decreasing_by
  rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)]
  omega

theorem lookup_refinement {width : Nat} (state : Store width) :
    machine (lookup state)=(WordHashErasedKernels.lookup (context state) (fuel state) (machine state)).1 ∧
    fuel (lookup state)=(WordHashErasedKernels.lookup (context state) (fuel state) (machine state)).2 ∧
    context (lookup state)=context state := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [lookup,WordHashErasedKernels.lookup,hz]
    · have hd : (fuel (step state)).val<(fuel state).val := by
        rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (step state) rfl
      simp only [step_machine,step_fuel,step_context] at hi
      rw [lookup,WordHashErasedKernels.lookup]
      simp only [hz,dite_false,WordHashInteriorStore.test_refinement]
      split
      · exact hi
      · exact ⟨rfl,rfl,rfl⟩

-- Proof-only execution profile; runtime lookup above allocates no counters.
def profile {width : Nat} (state : Store width) : Store width × Nat :=
  if _hz : (fuel state).val=0 then (state,4) else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state then
      let tail:=profile (step state)
      (tail.1,4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1+5+1+2+
        (WordHashInteriorStore.charged WordHashWordPacketStep.code state).2+tail.2)
    else (state,4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1)
termination_by (fuel state).val
decreasing_by
  rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)]
  omega

theorem profile_erasure {width : Nat} (state : Store width) : lookup state=(profile state).1 := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [lookup,profile,hz]
    · have hd : (fuel (step state)).val<(fuel state).val := by
        rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (step state) rfl
      rw [lookup,profile]
      simp only [hz,dite_false]
      split <;> simp only [hi]

theorem exact_lookup_work {width : Nat} (state : Store width) :
    (profile state).2=(WordHashWordLookupLoop.execute (context state) (fuel state) (machine state)).work := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [profile,WordHashWordLookupLoop.execute,hz]
    · have hd : (fuel (step state)).val<(fuel state).val := by
        rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (step state) rfl
      simp only [step_fuel,step_context,step_machine,WordHashErasedWordProgram.run_erasure] at hi
      rw [profile,WordHashWordLookupLoop.execute]
      simp only [hz,dite_false,WordHashInteriorStore.test_refinement,WordHashErasedWordProgram.test_erasure,
        WordHashWordProgram.test_work]
      split
      · simp only [hi,WordHashInteriorStore.exact_work]
      · rfl

def prepared {width : Nat} (state : Store width) : Store width :=
  let seeded:=WordHashInteriorStore.run WordHashWordQueryProgram.setupCode state
  WordHashFlatCaller.write seeded (.argument .initialized)
    (WordHashInteriorStore.evaluate WordHashWordQueryProgram.budgetCode seeded)

def query {width : Nat} (state : Store width) : Store width := lookup (prepared state)

theorem prepared_machine {width : Nat} (state : Store width) :
    machine (prepared state)=WordHashErasedWordProgram.run (context state) WordHashWordQueryProgram.setupCode (machine state) := by
  rw [prepared,WordHashInteriorStore.machine_write_argument,WordHashInteriorStore.machine_run]

theorem prepared_context {width : Nat} (state : Store width) : context (prepared state)=context state := by
  rw [prepared,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.context_run]

theorem prepared_fuel {width : Nat} (state : Store width) :
    fuel (prepared state)=WordHashErasedWordProgram.evaluate (context state)
      (WordHashErasedWordProgram.run (context state) WordHashWordQueryProgram.setupCode (machine state)) WordHashWordQueryProgram.budgetCode := by
  change WordHashInteriorStore.evaluate WordHashWordQueryProgram.budgetCode
    (WordHashInteriorStore.run WordHashWordQueryProgram.setupCode state)=_
  rw [WordHashInteriorStore.evaluate_refinement,WordHashInteriorStore.context_run,WordHashInteriorStore.machine_run]

theorem query_refinement {width : Nat} (state : Store width) :
    machine (query state)=(WordHashErasedKernels.query (context state) (machine state)).1 ∧
    fuel (query state)=(WordHashErasedKernels.query (context state) (machine state)).2 ∧
    context (query state)=context state := by
  have h:=lookup_refinement (prepared state)
  simp only [prepared_machine,prepared_context,prepared_fuel] at h
  exact h

def queryCharge {width : Nat} (state : Store width) : Nat :=
  (WordHashInteriorStore.charged WordHashWordQueryProgram.setupCode state).2+
    WordHashWordProgram.expressionWork WordHashWordQueryProgram.budgetCode+1+2+(profile (prepared state)).2

theorem exact_query_work {width : Nat} (state : Store width) :
    queryCharge state=(WordHashWordQueryProgram.execute (context state) (machine state)).work := by
  unfold queryCharge
  rw [WordHashInteriorStore.exact_work,exact_lookup_work,prepared_context,prepared_fuel,prepared_machine,
    WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.evaluate_erasure]
  simp only [WordHashWordQueryProgram.execute,WordHashWordProgram.expression_work]

-- Query preserves RAM and every non-packet register except the fuel slot.
-- These are the ownership facts needed to reuse one store after a search.
def readOnly : WordHashWordProgram.Code → Prop
  | .skip | .assign _ _ => True
  | .store _ _ => False
  | .sequence a b | .branch _ a b => readOnly a ∧ readOnly b

def readOnly_and {a b : Prop} : Decidable a → Decidable b → Decidable (a ∧ b)
  | isTrue ha,isTrue hb => isTrue ⟨ha,hb⟩
  | isFalse ha,_ => isFalse (fun h=>ha h.1)
  | _,isFalse hb => isFalse (fun h=>hb h.2)

instance readOnly_decidable : (code : WordHashWordProgram.Code) → Decidable (readOnly code)
  | .skip | .assign _ _ => isTrue True.intro
  | .store _ _ => isFalse (fun h=>h)
  | .sequence first second => readOnly_and (readOnly_decidable first) (readOnly_decidable second)
  | .branch _ yes no => readOnly_and (readOnly_decidable yes) (readOnly_decidable no)

theorem pure_read_only_memory {width : Nat} (code : WordHashWordProgram.Code)
    (state : WordHashWordProgram.Machine width) (ctx : WordHashWordProgram.Context width) (h : readOnly code) :
    (WordHashErasedWordProgram.run ctx code state).memory=state.memory := by
  induction code generalizing state with
  | skip | assign => rfl
  | store => exact False.elim h
  | sequence first second ihf ihs =>
    simp only [WordHashErasedWordProgram.run]
    rw [ihs _ h.2,ihf _ h.1]
  | branch test yes no ihy ihn =>
    simp only [WordHashErasedWordProgram.run]
    split
    · exact ihy state h.1
    · exact ihn state h.2

theorem run_read_only_heap {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) (h : readOnly code) :
    (WordHashInteriorStore.run code state).heap=state.heap := by
  have hm:=congrArg WordHashWordProgram.Machine.memory (WordHashInteriorStore.machine_run code state)
  rw [pure_read_only_memory code (machine state) (context state) h] at hm
  exact hm

theorem packet_step_read_only : readOnly WordHashWordPacketStep.code := by decide
theorem setup_read_only : readOnly WordHashWordQueryProgram.setupCode := by decide

theorem step_heap {width : Nat} (state : Store width) : (step state).heap=state.heap := by
  exact run_read_only_heap WordHashWordPacketStep.code state packet_step_read_only

theorem lookup_heap {width : Nat} (state : Store width) : (lookup state).heap=state.heap := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [lookup,hz]
    · have hd : (fuel (step state)).val<(fuel state).val := by
        rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (step state) rfl
      rw [lookup]
      simp only [hz,dite_false]
      split
      · exact hi.trans (step_heap state)
      · rfl

theorem query_heap {width : Nat} (state : Store width) : (query state).heap=state.heap := by
  rw [query,lookup_heap]
  exact run_read_only_heap WordHashWordQueryProgram.setupCode state setup_read_only

theorem step_other {width : Nat} (state : Store width) (location : WordHashCallerIR.Location)
    (hf : location≠.argument .initialized) (hp : ∀ reg,location≠.packet false reg) :
    (step state).registers location=state.registers location := by
  unfold step
  change (if location=WordHashCallerIR.Location.argument .initialized then _ else _)=_
  rw [ite_eq_right hf]
  exact WordHashInteriorStore.other_registers WordHashWordPacketStep.code state location hp

theorem lookup_other {width : Nat} (state : Store width) (location : WordHashCallerIR.Location)
    (hf : location≠.argument .initialized) (hp : ∀ reg,location≠.packet false reg) :
    (lookup state).registers location=state.registers location := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [lookup,hz]
    · have hd : (fuel (step state)).val<(fuel state).val := by
        rw [step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (step state) rfl
      rw [lookup]
      simp only [hz,dite_false]
      split
      · exact hi.trans (step_other state location hf hp)
      · rfl

theorem query_other {width : Nat} (state : Store width) (location : WordHashCallerIR.Location)
    (hf : location≠.argument .initialized) (hp : ∀ reg,location≠.packet false reg) :
    (query state).registers location=state.registers location := by
  rw [query,lookup_other (prepared state) location hf hp]
  unfold prepared
  change (if location=WordHashCallerIR.Location.argument .initialized then _ else _)=_
  rw [ite_eq_right hf]
  exact WordHashInteriorStore.other_registers WordHashWordQueryProgram.setupCode state location hp
end DynamicLexBFS.WordHashInteriorLookup
