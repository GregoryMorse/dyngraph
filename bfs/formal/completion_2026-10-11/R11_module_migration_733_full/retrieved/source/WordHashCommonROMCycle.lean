module
public import WordHashCommonROMCounter

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMCycle
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout)
open WordHashLookupPacket (word)
open WordHashCommonMetadataMachine (State Program execute run)
open WordHashCommonROMObservation (View view)

def Keeps {cfg : Layout} (r : WordHashCommonPrimitive.Register) : Program cfg → Prop
  | .core program => WordHashCommonPrimitive.Preserves r program
  | .readBase destination | .readMask destination => r≠destination
  | .captureBase _ | .captureMask _ => True
  | .sequence first second => Keeps r first ∧ Keeps r second

theorem run_keeps {cfg : Layout} (r : WordHashCommonPrimitive.Register) (program : Program cfg)
    (state : State cfg) (h : Keeps r program) : (run program state).core.registers r=state.core.registers r := by
  induction program generalizing state with
  | core p => exact WordHashCommonPrimitive.run_preserves r p state.core h
  | readBase | readMask => simp_all only [Keeps,run,WordHashCommonPrimitive.put,ite_false]
  | captureBase | captureMask => rfl
  | sequence first second ihf ihs => rw [run,ihs _ h.2,ihf _ h.1]

theorem step_keeps_fuel (cfg : Layout) : Keeps .fuel (WordHashCommonROMPrimitiveStep.program cfg) := by
  simp [Keeps,WordHashCommonROMPrimitiveStep.program,WordHashCommonROMFetch.program,WordHashCommonROMFetch.body,
    WordHashCommonROMDispatch.program,WordHashCommonROMDispatch.body,WordHashCommonROMDispatch.test,
    WordHashCommonROMDispatch.target,WordHashCommonLoaderPlan.register,WordHashCommonPrimitive.block,
    WordHashCommonPrimitive.Preserves,WordHashCommonPrimitive.atomPreserves]

theorem step_fuel (cfg : Layout) (state : State cfg) :
    (execute (WordHashCommonROMPrimitiveStep.program cfg) state).1.core.registers .fuel=state.core.registers .fuel := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  exact run_keeps .fuel _ state (step_keeps_fuel cfg)

def consume (cfg : Layout) : Program cfg := .core (WordHashCommonPrimitive.block
  [.literal .next (word (width cfg) 1),.binary .subtract .fuel .fuel .next])

theorem consume_length (cfg : Layout) (state : State cfg) : (execute (consume cfg) state).2.length=3 :=
  WordHashCommonPrimitive.block_length _ _

theorem consume_view (cfg : Layout) (state : State cfg) : view (execute (consume cfg) state).1=view state := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [consume,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,view]

theorem consume_fuel (cfg : Layout) (state : State cfg) :
    ((execute (consume cfg) state).1.core.registers .fuel).val=(state.core.registers .fuel).val-1 := by
  have effect : (execute (consume cfg) state).1.core.registers .fuel=
      WordHashCommonWord.subtract (state.core.registers .fuel) (word (width cfg) 1) := by
    rw [WordHashCommonMetadataMachine.execute_erasure]
    rfl
  rw [effect,WordHashCommonWord.subtract_eq,WordHashCommonCode.small_value cfg 1 (by decide)]
  exact WordHashLookupPacket.word_value _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (state.core.registers .fuel).isLt)

def program (cfg : Layout) : Program cfg :=
  .sequence (WordHashCommonROMPrimitiveStep.program cfg)
    (.sequence (WordHashCommonROMCounter.advance cfg) (consume cfg))

theorem cycle_length (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (execute (program (layout dataWidth reserved)) state).2.length≤44 := by
  have hs:=WordHashCommonROMPrimitiveStep.primitive_length dataWidth reserved state
  have hc:=WordHashCommonROMCounter.advance_length (layout dataWidth reserved)
    (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).1
  have hd:=consume_length (layout dataWidth reserved)
    (execute (WordHashCommonROMCounter.advance (layout dataWidth reserved))
      (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).1).1
  change ((execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).2++
    ((execute (WordHashCommonROMCounter.advance (layout dataWidth reserved))
      (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).1).2++
    (execute (consume (layout dataWidth reserved))
      (execute (WordHashCommonROMCounter.advance (layout dataWidth reserved))
        (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).1).1).2)).length≤44
  simp only [List.length_append]
  change (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).2.length≤35 at hs
  omega

theorem cycle_fuel (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    ((execute (program (layout dataWidth reserved)) state).1.core.registers .fuel).val=
      (state.core.registers .fuel).val-1 := by
  change ((execute (consume (layout dataWidth reserved))
    (execute (WordHashCommonROMCounter.advance (layout dataWidth reserved))
      (execute (WordHashCommonROMPrimitiveStep.program (layout dataWidth reserved)) state).1).1).1.core.registers .fuel).val=_
  rw [consume_fuel,WordHashCommonROMCounter.advance_fuel,step_fuel]

theorem plan_base (cfg : Layout) (op : WordHashCommonLoaderPlan.Op) (state : State cfg) :
    (WordHashCommonLoaderPlan.step op state).base=state.base := by cases op <;> rfl

theorem cycle_correct (dataWidth reserved pc : Nat) (op : WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth reserved)=
      word (width (layout dataWidth reserved)) pc)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth reserved state.core.memory pc op) :
    view (execute (program (layout dataWidth reserved)) state).1=
      view (WordHashCommonROMCounter.written dataWidth reserved (WordHashCommonLoaderPlan.step op state)
        (word (width (layout dataWidth reserved)) (pc+1))) := by
  have hs:=WordHashCommonROMPrimitiveStep.primitive_correct dataWidth reserved pc op state base stored loaded
  have hb:=congrArg (View.base) hs.1
  change (WordHashCommonROMPrimitiveStep.profile dataWidth reserved state).1.base=
    (WordHashCommonLoaderPlan.step op state).base at hb
  rw [plan_base,base] at hb
  have hc:=WordHashCommonROMCounter.advance_correct dataWidth reserved pc
    (WordHashCommonROMPrimitiveStep.profile dataWidth reserved state).1 hb hs.2.1
  have hv:=WordHashCommonROMCounter.written_congr dataWidth reserved
    (WordHashCommonROMPrimitiveStep.profile dataWidth reserved state).1 (WordHashCommonLoaderPlan.step op state)
    (word (width (layout dataWidth reserved)) (pc+1)) hs.1
  change view (execute (consume (layout dataWidth reserved))
    (execute (WordHashCommonROMCounter.advance (layout dataWidth reserved))
      (WordHashCommonROMPrimitiveStep.profile dataWidth reserved state).1).1).1=_
  rw [consume_view]
  exact hc.1.trans hv

end DynamicLexBFS.WordHashCommonROMCycle
