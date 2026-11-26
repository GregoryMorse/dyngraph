module
public import WordHashCommonROMLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMStoreSafety
open WordHashCommonLayout (Layout width privateWords past)
open WordHashCommonMetadataMachine (State)
open WordHashCommonLoaderPlan (Op Target step execute value offset emit fields image controls ready)

-- A property of every executed prefix, not a field supplied to a machine.
def Safe (cfg : Layout) : List Op → State cfg → Prop
  | [],_ => True
  | op::rest,state => (op=.store → (state.core.registers .x).val<past cfg) ∧ Safe cfg rest (step op state)

theorem execute_base (cfg : Layout) (ops : List Op) (state : State cfg) : (execute ops state).1.base=state.base := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih => simp only [execute,ih,WordHashCommonROMCycle.plan_base]

theorem safe_append (cfg : Layout) (first second : List Op) (state : State cfg) :
    Safe cfg (first++second) state ↔ Safe cfg first state ∧ Safe cfg second (execute first state).1 := by
  induction first generalizing state with
  | nil => simp only [List.nil_append,Safe,execute,true_and]
  | cons op rest ih => simp only [List.cons_append,Safe,execute,ih,and_assoc]

theorem value_safe (cfg : Layout) (destination : Target) (descriptor : WordHashCommonFieldGenerator.Value)
    (state : State cfg) : Safe cfg (value cfg.length cfg.slots destination descriptor) state := by
  cases descriptor <;> simp [value,offset,Safe]

theorem offset_x (cfg : Layout) (amount : Nat) (state : State cfg)
    (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth)) :
    (execute (value cfg.length cfg.slots .x (.offset amount)) state).1.core.registers .x=
      WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth+amount) := by
  simp [value,offset,execute,step,WordHashCommonLoaderPlan.register,WordHashCommonPrimitive.put,
    base,WordHashCommonFieldGenerator.add_words]

theorem offset_before (cfg : Layout) (amount : Nat) (room : amount<privateWords cfg) :
    (WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth+amount)).val<past cfg := by
  have hn : 2^cfg.dataWidth+amount<past cfg := by
    rw [WordHashCommonLayout.past_eq]
    exact Nat.add_lt_add_left room _
  have hf:=Nat.lt_trans hn (WordHashCommonLayout.fits cfg)
  rw [WordHashLookupPacket.word_value _ _ hf]
  exact hn

theorem emit_safe (cfg : Layout) (pc field : Nat) (descriptor : WordHashCommonFieldGenerator.Value)
    (state : State cfg) (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth))
    (room : 6*pc+field<privateWords cfg) : Safe cfg (emit cfg.length cfg.slots pc field descriptor) state := by
  rw [emit,safe_append]
  refine ⟨value_safe cfg .y descriptor state,?_⟩
  let middle:=(execute (value cfg.length cfg.slots .y descriptor) state).1
  change Safe cfg (value cfg.length cfg.slots .x (.offset (6*pc+field))++[.store]) middle
  rw [safe_append]
  refine ⟨value_safe cfg .x (.offset (6*pc+field)) middle,?_⟩
  dsimp only [Safe]
  constructor
  · intro _
    have hb : middle.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth) :=
      (execute_base cfg _ state).trans base
    rw [offset_x cfg _ middle hb]
    exact offset_before cfg _ room
  · trivial

theorem fields_safe (cfg : Layout) (pc : Nat) (descriptors : WordHashCommonGeneratedInstall.Fields)
    (n : Nat) (state : State cfg) (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth))
    (room : 6*pc+n≤privateWords cfg) : Safe cfg (fields cfg.length cfg.slots pc descriptors n) state := by
  induction n generalizing state with
  | zero => trivial
  | succ n ih =>
    rw [fields,safe_append]
    refine ⟨ih state base (by omega),?_⟩
    exact emit_safe cfg pc n _ _ ((execute_base cfg _ state).trans base) (by omega)

theorem image_safe (cfg : Layout) (pc : Nat) (entries : List WordHashCommonRawCompile.Cell)
    (state : State cfg) (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth))
    (room : pc+entries.length≤cfg.length) : Safe cfg (image cfg.length cfg.slots pc entries) state := by
  induction entries generalizing pc state with
  | nil => trivial
  | cons entry rest ih =>
    rw [image,safe_append]
    have pcroom : 6*pc+6≤privateWords cfg := by
      simp only [List.length_cons] at room
      dsimp only [privateWords]
      omega
    refine ⟨fields_safe cfg pc _ 6 state base pcroom,?_⟩
    exact ih (pc+1) _ ((execute_base cfg _ state).trans base) (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room)

theorem controls_safe (cfg : Layout) (stop : Nat) (state : State cfg)
    (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth)) :
    Safe cfg (controls cfg.length cfg.slots stop) state := by
  rw [controls,safe_append]
  refine ⟨emit_safe cfg cfg.length _ (.scalar 0) state base (by dsimp only [privateWords];omega),?_⟩
  let first:=(execute (emit cfg.length cfg.slots cfg.length (79+cfg.slots+1+0) (.scalar 0)) state).1
  change Safe cfg (emit cfg.length cfg.slots cfg.length (79+cfg.slots+1+1) (.scalar stop)++
    emit cfg.length cfg.slots cfg.length (79+cfg.slots+1+2) (.scalar stop)) first
  rw [safe_append]
  have hb : first.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth) := (execute_base cfg _ state).trans base
  refine ⟨emit_safe cfg cfg.length _ (.scalar stop) first hb (by dsimp only [privateWords];omega),?_⟩
  exact emit_safe cfg cfg.length _ (.scalar stop) _ ((execute_base cfg _ first).trans hb)
    (by dsimp only [privateWords];omega)

theorem ready_safe (cfg : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State cfg)
    (base : state.base=WordHashLookupPacket.word (width cfg) (2^cfg.dataWidth))
    (size : WordHashCommonRawCompile.size program≤cfg.length) : Safe cfg (ready cfg.length cfg.slots program) state := by
  rw [ready,safe_append]
  constructor
  · apply image_safe cfg 0 _ state base
    simpa only [WordHashCommonRawCompile.compile_length,Nat.zero_add] using size
  · exact controls_safe cfg _ _ ((execute_base cfg _ state).trans base)

theorem family_safe (dataWidth reserved : Nat) (entry : WordHashCommonFamily.Entry)
    (state : State (WordHashCommonROMLayout.layout dataWidth reserved))
    (base : state.base=WordHashLookupPacket.word (width (WordHashCommonROMLayout.layout dataWidth reserved)) (2^dataWidth)) :
    Safe (WordHashCommonROMLayout.layout dataWidth reserved) (WordHashCommonPlanCatalogue.code entry) state := by
  apply ready_safe (WordHashCommonROMLayout.layout dataWidth reserved) (WordHashCommonSourceTemplate.family entry) state base
  rw [WordHashCommonRawCompile.family_size]
  exact WordHashCommonFamily.source_size entry

end DynamicLexBFS.WordHashCommonROMStoreSafety
