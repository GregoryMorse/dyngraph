import WordHashInteriorPorts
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
end DynamicLexBFS.WordHashInteriorLookup
