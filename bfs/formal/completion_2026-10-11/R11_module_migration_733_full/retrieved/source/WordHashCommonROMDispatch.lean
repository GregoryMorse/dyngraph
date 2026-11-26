module
public import WordHashCommonROMFetch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDispatch
open WordHashCommonLayout (Layout width)
open WordHashLookupPacket (word)
open WordHashCommonLoaderPlan (Op Target register)
open WordHashCommonMetadataMachine (State)
open WordHashCommonPrimitive (Program)

def test (cfg : Layout) (r : WordHashCommonPrimitive.Register) (tag : Nat)
    (yes no : Program cfg) : Program cfg :=
  .sequence (.atom (.literal .next (word (width cfg) tag))) (.branch .equal r .next yes no)

def target (cfg : Layout) (instruction : Target → WordHashCommonPrimitive.Atom cfg) : Program cfg :=
  test cfg .a 0 (.atom (instruction .x)) (test cfg .a 1 (.atom (instruction .y)) (.atom (instruction .z)))

def body (cfg : Layout) : Program cfg :=
  test cfg .tag 1 (target cfg (fun t=>.move (register t) .b))
  (test cfg .tag 2 (target cfg (fun t=>.move (register t) .c))
  (test cfg .tag 3 (target cfg (fun t=>.move (register t) .d))
  (test cfg .tag 4 (target cfg (fun t=>.binary .add (register t) (register t) .z))
  (test cfg .tag 5 (target cfg (fun t=>.binary .bitAnd (register t) (register t) .z))
    (.atom (.store .x .y))))))

def program (cfg : Layout) : WordHashCommonMetadataMachine.Program cfg :=
  .sequence (.readBase .c) (.sequence (.readMask .d) (.core (body cfg)))

theorem body_bound (cfg : Layout) : WordHashCommonPrimitive.bound (body cfg)=15 := by
  simp only [body,test,target,register,WordHashCommonPrimitive.bound,WordHashCommonPrimitive.atomBound]
  rfl

theorem dispatch_length (cfg : Layout) (state : State cfg) :
    (WordHashCommonMetadataMachine.execute (program cfg) state).2.length≤17 := by
  have h:=WordHashCommonPrimitive.executed_bound (body cfg)
    (WordHashCommonPrimitive.put (WordHashCommonPrimitive.put state.core .c state.base) .d state.mask)
  rw [body_bound] at h
  simp only [program,WordHashCommonMetadataMachine.execute,WordHashCommonMetadataMachine.run,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem dispatch_pc (cfg : Layout) (state : State cfg) :
    (WordHashCommonMetadataMachine.execute (program cfg) state).1.core.registers .pc=state.core.registers .pc := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  change (WordHashCommonPrimitive.run (body cfg)
    (WordHashCommonPrimitive.put (WordHashCommonPrimitive.put state.core .c state.base) .d state.mask)).registers .pc=_
  have safe : WordHashCommonPrimitive.Preserves .pc (body cfg) := by
    simp [body,test,target,register,WordHashCommonPrimitive.Preserves,WordHashCommonPrimitive.atomPreserves]
  rw [WordHashCommonPrimitive.run_preserves .pc (body cfg) _ safe]
  rfl

theorem dispatch_correct (cfg : Layout) (op : Op) (state : State cfg)
    (tag : state.core.registers .tag=(WordHashCommonPlanCodec.encode cfg op).tag)
    (destination : state.core.registers .a=(WordHashCommonPlanCodec.encode cfg op).a)
    (payload : state.core.registers .b=(WordHashCommonPlanCodec.encode cfg op).b) :
    WordHashCommonROMObservation.view (WordHashCommonMetadataMachine.execute (program cfg) state).1=
      WordHashCommonROMObservation.view (WordHashCommonLoaderPlan.step op state) := by
  have h0:=WordHashCommonCode.small_value cfg 0 (by decide)
  have h1:=WordHashCommonCode.small_value cfg 1 (by decide)
  have h2:=WordHashCommonCode.small_value cfg 2 (by decide)
  have h3:=WordHashCommonCode.small_value cfg 3 (by decide)
  have h4:=WordHashCommonCode.small_value cfg 4 (by decide)
  have h5:=WordHashCommonCode.small_value cfg 5 (by decide)
  have h6:=WordHashCommonCode.small_value cfg 6 (by decide)
  rw [WordHashCommonMetadataMachine.execute_erasure]
  cases op with
  | literal t n | base t | mask t | add t | bitAnd t =>
    cases t <;>
      simp [program,body,target,test,WordHashCommonMetadataMachine.run,
        WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
        WordHashCommonPrimitive.compare,WordHashCommonPrimitive.calculate,register,
        WordHashCommonROMObservation.view,WordHashCommonLoaderPlan.step,tag,destination,payload,
        WordHashCommonPlanCodec.encode,WordHashCommonCode.pack,WordHashCommonPlanCodec.targetIndex,
        h0,h1,h2,h3,h4,h5,h6] at *
  | store =>
    simp [program,body,target,test,WordHashCommonMetadataMachine.run,
      WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
      WordHashCommonPrimitive.compare,WordHashCommonROMObservation.view,WordHashCommonLoaderPlan.step,
      tag,WordHashCommonPlanCodec.encode,WordHashCommonCode.pack,h1,h2,h3,h4,h5,h6]

end DynamicLexBFS.WordHashCommonROMDispatch
