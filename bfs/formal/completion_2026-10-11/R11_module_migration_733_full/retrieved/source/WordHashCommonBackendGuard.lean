module
public import WordHashCommonBackendLookupStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendGuard
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendSnapshot (snapshot Snapshot)
open WordHashCommonPrimitive (Comparison Register)

def reference {dataWidth : Nat} (comparison : Comparison) (left right : Word dataWidth) : Bool :=
  match comparison with
  | .equal => decide (left.val=right.val)
  | .less => decide (left.val<right.val)

theorem compare_data (cfg : Layout) (comparison : Comparison) (left right : Word cfg.dataWidth) :
    WordHashCommonPrimitive.compare (layout:=cfg) comparison (WordHashCommonRAM.data cfg left) (WordHashCommonRAM.data cfg right)=
      reference comparison left right := by cases comparison <;> rfl

theorem data_generate_other (cfg : Layout) (destination target : Register) (literal : Nat)
    (state : WordHashCommonMetadataMachine.State cfg) (different : target≠destination) (notZ : target≠.z) :
    (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate cfg destination (.data literal)) state).1.core.registers target=
      state.core.registers target := by
  simp [WordHashCommonMetadataMachine.execute_erasure,WordHashCommonFieldGenerator.generate,
    WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,different,notZ]

def tail (dataWidth literal : Nat) : Program dataWidth :=
  .sequence (.read .value .x) (.core (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)))

theorem tail_facts (dataWidth literal : Nat) (state : State dataWidth) (cache : Cache dataWidth state) :
    snapshot (execute (tail dataWidth literal) state).1=snapshot state ∧
    (execute (tail dataWidth literal) state).1.machine.core.registers .x=state.extra .value ∧
    (execute (tail dataWidth literal) state).1.machine.core.registers .y=
      WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth literal) := by
  let before:=(execute (.read .value .x) state).1
  have hg:=WordHashCommonFieldGenerator.generated (layout dataWidth budget) .y (.data literal) before.machine (by decide) cache.1 cache.2.1
  have hx:=data_generate_other (layout dataWidth budget) .y .x literal before.machine (by decide) (by decide)
  have hg' : (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.core.memory=state.machine.core.memory ∧
      (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.base=state.machine.base ∧
      (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.mask=state.machine.mask := by
    simp only [WordHashCommonMetadataMachine.execute_erasure]
    exact ⟨hg.1,hg.2.2.1,hg.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  · change Snapshot.mk
        (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.core.memory state.extra
        (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.base
        (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.mask=snapshot state
    rw [hg'.1,hg'.2.1,hg'.2.2]
    rfl
  · exact hx
  · change (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal)) before.machine).1.core.registers .y=_
    exact hg.2.1

theorem tail_count (dataWidth literal : Nat) (state : State dataWidth) : (execute (tail dataWidth literal) state).2≤4 := by
  have hg:=WordHashCommonFieldGenerator.generation_cost (layout dataWidth budget) .y (.data literal)
    (execute (.read .value .x) state).1.machine
  rw [tail,WordHashCommonBackendMachine.sequence_count]
  change 1+(WordHashCommonMetadataMachine.execute _ _).2.length≤4
  omega

def program (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth (.register location)) (tail dataWidth literal)

def profile (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) (comparison : Comparison)
    (state : State dataWidth) : (State dataWidth × Bool) × Nat :=
  let checked:=execute (program dataWidth location literal) state
  ((checked.1,WordHashCommonPrimitive.compare comparison (checked.1.machine.core.registers .x) (checked.1.machine.core.registers .y)),checked.2+1)

theorem profile_state (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) (comparison : Comparison) (state : State dataWidth) :
    (profile dataWidth location literal comparison state).1.1=
      (execute (tail dataWidth literal) (execute (WordHashCommonBackendActions.source dataWidth (.register location)) state).1).1 := rfl

theorem profile_correct (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) (comparison : Comparison)
    (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (profile dataWidth location literal comparison state).1.1 physical ∧
    Cache dataWidth (profile dataWidth location literal comparison state).1.1 ∧
    (profile dataWidth location literal comparison state).1.2=
      reference comparison (physical.store.registers location) (word dataWidth literal) ∧
    (profile dataWidth location literal comparison state).2≤10 := by
  obtain ⟨address,value,hr⟩:=h
  let original : WordHashStackPrimitive.Machine dataWidth:=⟨physical,address,value⟩
  let sourced:=(execute (WordHashCommonBackendActions.source dataWidth (.register location)) state).1
  have hs:=WordHashCommonBackendAtomic.source_refines dataWidth (.register location) state original hr cache
  have ht:=tail_facts dataWidth literal sourced hs.2
  have hp:=WordHashCommonBackendSnapshot.transport_rep hs.1 ht.1
  have hc:=WordHashCommonBackendSnapshot.transport_cache hs.2 ht.1
  refine ⟨⟨address,physical.store.registers location,?_⟩,?_,?_,?_⟩
  · rw [profile_state]
    exact hp
  · rw [profile_state]
    exact hc
  · have hx : (execute (tail dataWidth literal) sourced).1.machine.core.registers .x=
        WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers location) :=
      ht.2.1.trans (hs.1.fields .value)
    have hy:=ht.2.2
    change WordHashCommonPrimitive.compare comparison
      ((execute (tail dataWidth literal) sourced).1.machine.core.registers .x)
      ((execute (tail dataWidth literal) sourced).1.machine.core.registers .y)=_
    rw [hx,hy]
    exact compare_data (layout dataWidth budget) comparison (physical.store.registers location) (word dataWidth literal)
  · have ha:=WordHashCommonBackendAtomic.source_count dataWidth (.register location) state
    have hb:=tail_count dataWidth literal sourced
    dsimp only [sourced] at hb
    change (execute (program dataWidth location literal) state).2+1≤10
    rw [program,WordHashCommonBackendMachine.sequence_count]
    omega

theorem profile_ready (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) (comparison : Comparison)
    (state : State dataWidth) (h : WordHashCommonBackendCore.Ready dataWidth state) :
    WordHashCommonBackendCore.Ready dataWidth (profile dataWidth location literal comparison state).1.1 := by
  obtain ⟨cache,physical,hr⟩:=h
  have hs:=profile_correct dataWidth location literal comparison state physical hr cache
  exact WordHashCommonBackendCore.ready_of_core dataWidth _ _ hs.1 hs.2.1

theorem profile_memory (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) (comparison : Comparison)
    (state : State dataWidth) (h : WordHashCommonBackendCore.Ready dataWidth state) :
    (profile dataWidth location literal comparison state).1.1.machine.core.memory=state.machine.core.memory := by
  obtain ⟨cache,physical,address,value,hr⟩:=h
  have hs:=WordHashCommonBackendActions.register_load_facts dataWidth location state.machine cache.1 cache.2.1
  have sourceMemory : (execute (WordHashCommonBackendActions.source dataWidth (.register location)) state).1.machine.core.memory=state.machine.core.memory := hs.1
  have sourceCache:=(WordHashCommonBackendAtomic.source_refines dataWidth (.register location) state ⟨physical,address,value⟩ hr cache).2
  rw [profile_state]
  exact (congrArg Snapshot.memory (tail_facts dataWidth literal _ sourceCache).1).trans sourceMemory

end DynamicLexBFS.WordHashCommonBackendGuard
