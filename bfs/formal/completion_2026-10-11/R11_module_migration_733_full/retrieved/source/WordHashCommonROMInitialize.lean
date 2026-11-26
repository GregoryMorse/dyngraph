module
public import WordHashCommonROMInstall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMInitialize
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout)
open WordHashCommonLoaderPlan (Op execute)
open WordHashCommonMetadataMachine (State)

-- A fixed instruction list emits the actual ROM words. Its construction is
-- separate from this counter, just as for the algorithm's other code.
def write (offset value : Nat) : List Op :=
  WordHashCommonLoaderPlan.emit WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
    WordHashCommonFamily.codeCapacity (79+WordHashCommonFamily.scratchCapacity+5+offset) (.scalar value)

theorem write_length (offset value : Nat) : (write offset value).length=5 := rfl

theorem emitted_correct (cfg : WordHashCommonLayout.Layout) (pc field value : Nat) (state : State cfg)
    (base : state.base=word (width cfg) (2^cfg.dataWidth))
    (mask : state.mask=word (width cfg) (2^cfg.dataWidth-1)) :
    (execute (WordHashCommonLoaderPlan.emit cfg.length cfg.slots pc field (.scalar value)) state).1.core.memory=
      WordHashCommonRAM.write state.core.memory (WordHashCommonLayout.codeAddress cfg pc field) (word (width cfg) value) ∧
    (execute (WordHashCommonLoaderPlan.emit cfg.length cfg.slots pc field (.scalar value)) state).1.base=state.base ∧
    (execute (WordHashCommonLoaderPlan.emit cfg.length cfg.slots pc field (.scalar value)) state).1.mask=state.mask := by
  simp only [WordHashCommonLoaderPlan.emit_execute,WordHashCommonMetadataMachine.execute_erasure]
  exact WordHashCommonGeneratedInstall.emit_correct cfg pc field (.scalar value) state base mask

theorem write_correct (dataWidth reserved offset value : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth reserved)) (2^dataWidth-1)) :
    (execute (write offset value) state).1.core.memory=
      WordHashCommonRAM.write state.core.memory (WordHashCommonROMLayout.address dataWidth reserved offset)
        (word (width (layout dataWidth reserved)) value) ∧
    (execute (write offset value) state).1.base=state.base ∧
    (execute (write offset value) state).1.mask=state.mask := by
  have hc:=emitted_correct (layout dataWidth reserved) WordHashCommonFamily.codeCapacity
    (79+WordHashCommonFamily.scratchCapacity+5+offset) value state base mask
  have addressEq:=WordHashCommonROMLayout.emitter_address dataWidth reserved offset
  change WordHashCommonLayout.codeAddress (layout dataWidth reserved) WordHashCommonFamily.codeCapacity
    (79+WordHashCommonFamily.scratchCapacity+5+offset)=WordHashCommonROMLayout.address dataWidth reserved offset at addressEq
  rw [addressEq] at hc
  exact hc

def fields (pc : Nat) (op : Op) : Nat → List Op
  | 0 => []
  | n+1 => fields pc op n++write (6*pc+n) (WordHashCommonPlanCodec.rawField op n)

theorem fields_length (pc : Nat) (op : Op) (n : Nat) : (fields pc op n).length=5*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fields,List.length_append,write_length,ih,Nat.mul_succ]

theorem fields_correct (dataWidth reserved pc : Nat) (op : Op) (n : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth reserved)) (2^dataWidth-1)) :
    (execute (fields pc op n) state).1.core.memory=
      WordHashCommonROMInstall.fields dataWidth reserved state.core.memory pc op n ∧
    (execute (fields pc op n) state).1.base=state.base ∧
    (execute (fields pc op n) state).1.mask=state.mask := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have hw:=write_correct dataWidth reserved (6*pc+n) (WordHashCommonPlanCodec.rawField op n)
      (execute (fields pc op n) state).1 (ih.2.1.trans base) (ih.2.2.trans mask)
    rw [fields,WordHashCommonLoaderPlan.execute_append]
    exact ⟨by rw [hw.1,ih.1];rfl,hw.2.1.trans ih.2.1,hw.2.2.trans ih.2.2⟩

def image : Nat → List Op → List Op
  | _,[] => []
  | pc,op::rest => fields pc op 6++image (pc+1) rest

theorem image_length (pc : Nat) (ops : List Op) : (image pc ops).length=30*ops.length := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op rest ih =>
    simp only [image,List.length_append,fields_length,ih,List.length_cons,Nat.mul_succ]
    <;> omega

theorem image_correct (dataWidth reserved pc : Nat) (ops : List Op) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth reserved)) (2^dataWidth-1)) :
    (execute (image pc ops) state).1.core.memory=WordHashCommonROMInstall.install dataWidth reserved state.core.memory pc ops ∧
    (execute (image pc ops) state).1.base=state.base ∧
    (execute (image pc ops) state).1.mask=state.mask := by
  induction ops generalizing pc state with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons op rest ih =>
    have hf:=fields_correct dataWidth reserved pc op 6 state base mask
    have hi:=ih (pc+1) (execute (fields pc op 6) state).1 (hf.2.1.trans base) (hf.2.2.trans mask)
    rw [image,WordHashCommonLoaderPlan.execute_append]
    exact ⟨by rw [hi.1,hf.1];rfl,hi.2.1.trans hf.2.1,hi.2.2.trans hf.2.2⟩

def initializer : List Op := image 0 WordHashCommonROMInstall.nativeCode

@[irreducible] def configure (dataWidth reserved pc : Nat) (ops : List Op) (state : State (layout dataWidth reserved)) :
    State (layout dataWidth reserved) × Nat :=
  let configured:=WordHashCommonMetadataMachine.start (layout dataWidth reserved) state
  let emitted:=execute (image pc ops) configured.1
  (emitted.1,configured.2+emitted.2.length)

theorem configured_count (dataWidth reserved : Nat) (program : List Op) (state : State (layout dataWidth reserved)) :
    (WordHashCommonMetadataMachine.start (layout dataWidth reserved) state).2+
      (execute program (WordHashCommonMetadataMachine.start (layout dataWidth reserved) state).1).2.length=
        6*dataWidth+8+program.length := by
  have hc:=WordHashCommonMetadataMachine.initialized (layout dataWidth reserved) state
  have count : (WordHashCommonMetadataMachine.start (layout dataWidth reserved) state).2=6*dataWidth+8 := hc.2.2.2
  rw [count,WordHashCommonLoaderPlan.execute_length]

theorem configured_image (dataWidth reserved pc : Nat) (ops : List Op) (state : State (layout dataWidth reserved)) :
    (configure dataWidth reserved pc ops state).1.core.memory=
      WordHashCommonROMInstall.install dataWidth reserved state.core.memory pc ops ∧
    (configure dataWidth reserved pc ops state).2=6*dataWidth+8+30*ops.length := by
  have hc:=WordHashCommonMetadataMachine.initialized (layout dataWidth reserved) state
  have hi:=image_correct dataWidth reserved pc ops
    (WordHashCommonMetadataMachine.start (layout dataWidth reserved) state).1 hc.2.1 hc.2.2.1
  constructor
  · unfold configure
    rw [hi.1,hc.1]
  · have count:=configured_count dataWidth reserved (image pc ops) state
    rw [image_length] at count
    unfold configure
    exact count

def profile (dataWidth : Nat) (state : State (layout dataWidth WordHashCommonROMLayout.budget)) :
    State (layout dataWidth WordHashCommonROMLayout.budget) × Nat :=
  configure dataWidth WordHashCommonROMLayout.budget 0 WordHashCommonROMInstall.nativeCode state

theorem initialized_image (dataWidth : Nat) (state : State (layout dataWidth WordHashCommonROMLayout.budget)) :
    (profile dataWidth state).1.core.memory=
      WordHashCommonROMInstall.install dataWidth WordHashCommonROMLayout.budget state.core.memory 0 WordHashCommonROMInstall.nativeCode ∧
    (profile dataWidth state).2=6*dataWidth+8+30*WordHashCommonROMInstall.nativeCode.length :=
  configured_image dataWidth WordHashCommonROMLayout.budget 0 WordHashCommonROMInstall.nativeCode state

theorem initialized_loaded (dataWidth : Nat) (state : State (layout dataWidth WordHashCommonROMLayout.budget)) :
    WordHashCommonROMInstall.ImageLoaded dataWidth WordHashCommonROMLayout.budget (profile dataWidth state).1.core.memory
      0 WordHashCommonROMInstall.nativeCode := by
  rw [(initialized_image dataWidth state).1]
  exact WordHashCommonROMInstall.actual_catalogue_loaded dataWidth state.core.memory

theorem initialized_rep (dataWidth : Nat) (state : State (layout dataWidth WordHashCommonROMLayout.budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth WordHashCommonROMLayout.budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth WordHashCommonROMLayout.budget) state.core.memory logical) :
    WordHashCommonRAM.Rep (layout dataWidth WordHashCommonROMLayout.budget) (profile dataWidth state).1.core.memory logical := by
  rw [(initialized_image dataWidth state).1]
  exact WordHashCommonROMInstall.install_rep dataWidth _ state.core.memory logical h 0 _
    (by simpa only [Nat.zero_add] using WordHashCommonROMInstall.actual_catalogue_room)

end DynamicLexBFS.WordHashCommonROMInitialize
