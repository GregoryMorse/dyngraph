module
public import WordHashCommonColdWords
public import WordHashCommonMetadataMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonColdRuntime
open WordHashCommonLayout (Layout)
open WordHashCommonPrimitive (Machine Program)

def repeated (cfg : Layout) : Nat→Program cfg
  | 0 => .skip
  | n+1 => .sequence (WordHashCommonColdWords.body cfg) (repeated cfg n)

def program (cfg : Layout) : Program cfg :=
  .sequence (WordHashCommonColdWords.seed cfg) (.sequence (repeated cfg cfg.dataWidth) (WordHashCommonColdWords.finish cfg))

def run (cfg : Layout) (state : WordHashCommonMetadataMachine.State cfg) :=
  WordHashCommonMetadataMachine.run (.sequence (.core (program cfg)) (WordHashCommonMetadataMachine.captures cfg)) state

def charge (cfg : Layout) (state : WordHashCommonMetadataMachine.State cfg) :=
  (WordHashCommonMetadataMachine.execute (.sequence (.core (program cfg)) (WordHashCommonMetadataMachine.captures cfg)) state).2.length

def nodes {cfg : Layout} : Program cfg→Nat
  | .skip | .atom _ => 1
  | .sequence first second => 1+nodes first+nodes second
  | .branch _ _ _ yes no => 1+nodes yes+nodes no

theorem repeated_count (cfg : Layout) (n : Nat) (state : Machine cfg) :
    (WordHashCommonPrimitive.execute (repeated cfg n) state).2.length=5*n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    simp only [repeated,WordHashCommonPrimitive.execute,List.length_append,WordHashCommonColdWords.body_length,ih]
    omega

theorem repeated_erasure (cfg : Layout) (n : Nat) (state : Machine cfg) (fuel : (state.registers .fuel).val=n) :
    (WordHashCommonColdWords.loop cfg state).1=WordHashCommonPrimitive.run (repeated cfg n) state := by
  induction n generalizing state with
  | zero => rw [WordHashCommonColdWords.loop,fuel];rfl
  | succ n ih =>
    have nonzero : ¬ (state.registers .fuel).val=0 := by omega
    have nextFuel : ((WordHashCommonPrimitive.run (WordHashCommonColdWords.body cfg) state).registers .fuel).val=n := by
      rw [←WordHashCommonPrimitive.execute_erasure,WordHashCommonColdWords.body_fuel_value,fuel]
      omega
    rw [WordHashCommonColdWords.loop]
    simp only [nonzero,ite_false,WordHashCommonPrimitive.execute_erasure]
    exact ih _ nextFuel

theorem cold_erasure (cfg : Layout) (state : Machine cfg) :
    (WordHashCommonColdWords.profile cfg state).1=WordHashCommonPrimitive.run (program cfg) state := by
  have fuel : ((WordHashCommonPrimitive.run (WordHashCommonColdWords.seed cfg) state).registers .fuel).val=cfg.dataWidth := by
    rw [WordHashCommonColdWords.seed_fuel]
    exact WordHashCommonColdWords.data_width_value cfg
  simp only [WordHashCommonColdWords.profile,WordHashCommonPrimitive.execute_erasure]
  rw [repeated_erasure cfg cfg.dataWidth _ fuel]
  rfl

theorem erasure (cfg : Layout) (state : WordHashCommonMetadataMachine.State cfg) :
    (WordHashCommonMetadataMachine.start cfg state).1=run cfg state := by
  simp only [WordHashCommonMetadataMachine.start,cold_erasure,WordHashCommonMetadataMachine.execute_erasure,run,
    WordHashCommonMetadataMachine.run]

theorem correct_cost (cfg : Layout) (state : WordHashCommonMetadataMachine.State cfg) :
    (run cfg state).core.memory=state.core.memory ∧
      (run cfg state).base=WordHashLookupPacket.word (WordHashCommonLayout.width cfg) (2^cfg.dataWidth) ∧
      (run cfg state).mask=WordHashLookupPacket.word (WordHashCommonLayout.width cfg) (2^cfg.dataWidth-1) ∧
      charge cfg state=5*cfg.dataWidth+7 := by
  have correct:=WordHashCommonMetadataMachine.initialized cfg state
  rw [erasure] at correct
  refine ⟨correct.1,correct.2.1,correct.2.2.1,?_⟩
  have seedCount (s : Machine cfg) : (WordHashCommonPrimitive.execute (WordHashCommonColdWords.seed cfg) s).2.length=2 :=
    WordHashCommonPrimitive.block_length _ _
  have finishCount (s : Machine cfg) : (WordHashCommonPrimitive.execute (WordHashCommonColdWords.finish cfg) s).2.length=3 :=
    WordHashCommonPrimitive.block_length _ _
  have programCount (s : Machine cfg) : (WordHashCommonPrimitive.execute (program cfg) s).2.length=5*cfg.dataWidth+5 := by
    simp only [program,WordHashCommonPrimitive.execute,List.length_append]
    rw [seedCount,repeated_count,finishCount]
    omega
  change ((WordHashCommonPrimitive.execute (program cfg) state.core).2++[WordHashCommonPrimitive.Event.move,WordHashCommonPrimitive.Event.move]).length=5*cfg.dataWidth+7
  simp only [List.length_append,programCount,List.length_cons,List.length_nil] <;> omega

theorem source_nodes (cfg : Layout) : nodes (program cfg)=10*cfg.dataWidth+13 := by
  have repeatedNodes (n : Nat) : nodes (repeated cfg n)=10*n+1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [repeated,nodes,WordHashCommonColdWords.body,WordHashCommonPrimitive.block,ih]
      omega
  simp only [program,nodes,WordHashCommonColdWords.seed,WordHashCommonColdWords.finish,WordHashCommonPrimitive.block,repeatedNodes]
  omega

end DynamicLexBFS.WordHashCommonColdRuntime
