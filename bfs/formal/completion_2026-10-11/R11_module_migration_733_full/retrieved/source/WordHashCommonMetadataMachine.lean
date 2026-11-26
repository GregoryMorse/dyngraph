module
public import WordHashCommonColdWords

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonMetadataMachine
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonPrimitive (Register)

-- Two protected COMMON-WORD registers extend the previous eleven-word CPU.
-- These are explicit state, not assumed results or desired-cost fields.
structure State (layout : Layout) where
  core : WordHashCommonPrimitive.Machine layout
  base : Word (width layout)
  mask : Word (width layout)

inductive PrivateRegister where
  | ordinary (r : Register)
  | base | mask
  deriving DecidableEq

def registers : List PrivateRegister := WordHashCommonPrimitive.registers.map PrivateRegister.ordinary ++ [.base,.mask]

theorem registers_complete (r : PrivateRegister) : r∈registers := by
  cases r with
  | ordinary r =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨r,WordHashCommonPrimitive.registers_complete r,rfl⟩
  | base | mask => simp [registers]

theorem registers_length : registers.length=13 := rfl

inductive Program (layout : Layout) where
  | core (program : WordHashCommonPrimitive.Program layout)
  | readBase (destination : Register)
  | readMask (destination : Register)
  | captureBase (source : Register)
  | captureMask (source : Register)
  | sequence (first second : Program layout)

def run {layout : Layout} : Program layout → State layout → State layout
  | .core program,state => {state with core:=WordHashCommonPrimitive.run program state.core}
  | .readBase destination,state => {state with core:=WordHashCommonPrimitive.put state.core destination state.base}
  | .readMask destination,state => {state with core:=WordHashCommonPrimitive.put state.core destination state.mask}
  | .captureBase source,state => {state with base:=state.core.registers source}
  | .captureMask source,state => {state with mask:=state.core.registers source}
  | .sequence first second,state => run second (run first state)

def execute {layout : Layout} : Program layout → State layout → State layout × List WordHashCommonPrimitive.Event
  | .core program,state =>
    let out:=WordHashCommonPrimitive.execute program state.core
    ({state with core:=out.1},out.2)
  | .readBase destination,state => (run (.readBase destination) state,[.move])
  | .readMask destination,state => (run (.readMask destination) state,[.move])
  | .captureBase source,state => (run (.captureBase source) state,[.move])
  | .captureMask source,state => (run (.captureMask source) state,[.move])
  | .sequence first second,state =>
    let before:=execute first state
    let after:=execute second before.1
    (after.1,before.2++after.2)

theorem execute_erasure {layout : Layout} (program : Program layout) (state : State layout) :
    (execute program state).1=run program state := by
  induction program generalizing state with
  | core program => simp only [execute,run,WordHashCommonPrimitive.execute_erasure]
  | readBase | readMask | captureBase | captureMask => rfl
  | sequence first second ihf ihs => simp only [execute,run,ihf,ihs]

def captures (layout : Layout) : Program layout := .sequence (.captureBase .a) (.captureMask .b)

def start (layout : Layout) (state : State layout) : State layout × Nat :=
  let built:=WordHashCommonColdWords.profile layout state.core
  let stored:=execute (captures layout) {state with core:=built.1}
  (stored.1,built.2+stored.2.length)

theorem initialized (layout : Layout) (state : State layout) :
    (start layout state).1.core.memory=state.core.memory ∧
    (start layout state).1.base=word (width layout) (2^layout.dataWidth) ∧
    (start layout state).1.mask=word (width layout) (2^layout.dataWidth-1) ∧
    (start layout state).2=6*layout.dataWidth+8 := by
  have hc:=WordHashCommonColdWords.correct_cost layout state.core
  dsimp only [start,captures,execute,run,List.length_cons,List.length_nil,List.cons_append,List.nil_append]
  exact ⟨hc.1,hc.2.1,hc.2.2.1,by rw [hc.2.2.2]⟩

end DynamicLexBFS.WordHashCommonMetadataMachine
