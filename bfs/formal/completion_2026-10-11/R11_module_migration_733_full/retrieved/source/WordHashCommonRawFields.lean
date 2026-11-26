module
public import WordHashCommonRawCompile

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonRawFields
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonSourceTemplate (Opcode)
open WordHashCommonRawCompile (Cell Targets)
open WordHashCommonFieldGenerator (Value meaning)
open WordHashCommonGeneratedInstall (Fields pack fieldsMeaning)
open WordHashCommonMetadataMachine (State Program run execute)

-- These descriptors have no machine width parameter and retain raw data
-- literals. The executed generator performs the data-width masking.
def describe : Cell → Fields
  | .halt => pack 0 (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .expression opcode next => match opcode with
    | .literal destination value => pack 1 (.scratch destination) (.data value) (.scalar 0) (.scalar 0) (.scalar next)
    | .register destination location => pack 2 (.scratch destination) (.register location) (.scalar 0) (.scalar 0) (.scalar next)
    | .binary operation destination left right =>
      pack (match operation with | .add => 3 | .subtract => 4 | .multiply => 5)
        (.scratch destination) (.scratch left) (.scratch right) .mask (.scalar next)
    | .load destination address => pack 6 (.scratch destination) (.scratch address) (.scalar 0) (.scalar 0) (.scalar next)
  | .assign location next => pack 7 (.register location) (.scratch 0) (.scalar 0) (.scalar 0) (.scalar next)
  | .store next => pack 8 (.scratch 0) (.scratch 1) (.scalar 0) (.scalar 0) (.scalar next)
  | .jump next => pack 9 (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar next)
  | .branch comparison yes no =>
    pack (match comparison with | .equal => 10 | .less => 11)
      (.scratch 0) (.scratch 1) (.scalar yes) (.scalar no) (.scalar 0)

theorem control_value (layout : Layout) (value : Nat) (fits : value<2^layout.addressWidth) :
    WordHashCommonRAM.control layout (word layout.addressWidth value)=word (width layout) value := by
  rw [WordHashCommonRAM.control,WordHashCommonWord.embed_word,WordHashLookupPacket.word_value _ _ fits]

theorem describe_correct (layout : Layout) (entry : Cell) (limit : Nat) (fits : limit<2^layout.addressWidth)
    (targets : Targets limit entry) :
    fieldsMeaning layout (describe entry)=WordHashCommonCode.encode layout (WordHashCommonRawCompile.cell layout.dataWidth layout.addressWidth entry) := by
  cases entry with
  | halt => rfl
  | expression opcode next =>
    have hc:=control_value layout next (Nat.lt_of_le_of_lt targets fits)
    cases opcode with
    | literal destination value =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRawCompile.cell,WordHashCommonSourceTemplate.instruction,hc]
    | register destination location =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRawCompile.cell,WordHashCommonSourceTemplate.instruction,hc]
    | load destination address =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRawCompile.cell,WordHashCommonSourceTemplate.instruction,hc]
    | binary operation destination left right =>
      cases operation <;> simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRawCompile.cell,WordHashCommonSourceTemplate.instruction,hc]
  | assign location next =>
    have hc:=control_value layout next (Nat.lt_of_le_of_lt targets fits)
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,WordHashCommonRawCompile.cell,hc]
  | store next =>
    have hc:=control_value layout next (Nat.lt_of_le_of_lt targets fits)
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,WordHashCommonRawCompile.cell,hc]
  | jump next =>
    have hc:=control_value layout next (Nat.lt_of_le_of_lt targets fits)
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,WordHashCommonRawCompile.cell,hc]
  | branch comparison yes no =>
    have hy:=control_value layout yes (Nat.lt_of_le_of_lt targets.1 fits)
    have hn:=control_value layout no (Nat.lt_of_le_of_lt targets.2 fits)
    cases comparison <;> simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
      WordHashCommonRawCompile.cell,hy,hn]

def installCell (layout : Layout) (pc : Nat) (entry : Cell) : Program layout :=
  WordHashCommonGeneratedInstall.fields layout pc (describe entry) 6

theorem cell_correct (layout : Layout) (pc : Nat) (entry : Cell) (limit : Nat) (state : State layout)
    (fits : limit<2^layout.addressWidth) (targets : Targets limit entry)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (installCell layout pc entry) state).core.memory=WordHashCommonInstall.installCell layout state.core.memory pc
      (WordHashCommonRawCompile.cell layout.dataWidth layout.addressWidth entry) ∧
    (run (installCell layout pc entry) state).base=state.base ∧
    (run (installCell layout pc entry) state).mask=state.mask := by
  have h:=WordHashCommonGeneratedInstall.fields_correct layout pc (describe entry) 6 state base mask
  rw [describe_correct layout entry limit fits targets] at h
  exact h

theorem cell_cost (layout : Layout) (pc : Nat) (entry : Cell) (state : State layout) :
    (execute (installCell layout pc entry) state).2.length≤42 := WordHashCommonGeneratedInstall.fields_cost layout pc _ 6 state

def image (layout : Layout) : Nat → List Cell → Program layout
  | _,[] => .core .skip
  | pc,entry::rest => .sequence (installCell layout pc entry) (image layout (pc+1) rest)

theorem image_correct (layout : Layout) (pc : Nat) (entries : List Cell) (limit : Nat) (state : State layout)
    (fits : limit<2^layout.addressWidth) (targets : ∀ entry,entry∈entries → Targets limit entry)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (image layout pc entries) state).core.memory=WordHashCommonImage.install layout state.core.memory pc
      (entries.map (WordHashCommonRawCompile.cell layout.dataWidth layout.addressWidth)) ∧
    (run (image layout pc entries) state).base=state.base ∧
    (run (image layout pc entries) state).mask=state.mask := by
  induction entries generalizing pc state with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons entry rest ih =>
    have hc:=cell_correct layout pc entry limit state fits (targets entry (by simp)) base mask
    have hr:=ih (pc+1) (run (installCell layout pc entry) state)
      (fun item member=>targets item (List.mem_cons_of_mem _ member)) (hc.2.1.trans base) (hc.2.2.trans mask)
    dsimp only [image,run,List.map_cons]
    exact ⟨by rw [hr.1,hc.1];rfl,hr.2.1.trans hc.2.1,hr.2.2.trans hc.2.2⟩

theorem image_cost (layout : Layout) (pc : Nat) (entries : List Cell) (state : State layout) :
    (execute (image layout pc entries) state).2.length≤42*entries.length := by
  induction entries generalizing pc state with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    have hc:=cell_cost layout pc entry state
    have hr:=ih (pc+1) (execute (installCell layout pc entry) state).1
    simp only [image,execute,List.length_append,List.length_cons]
    omega

end DynamicLexBFS.WordHashCommonRawFields
