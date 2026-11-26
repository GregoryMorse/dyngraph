module
public import WordHashCommonROMDirectoryIndex

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryReader
open WordHashCommonLayout (Layout width privateWords)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State Program execute run)
open WordHashCommonROMObservation (View view)
open WordHashLookupPacket (word)

def body (cfg : Layout) : WordHashCommonPrimitive.Program cfg := WordHashCommonPrimitive.block
  [.literal .d (word (width cfg) (privateWords cfg+WordHashCommonROMDirectoryLayout.start)),
   .binary .add .c .c .d,.literal .d (word (width cfg) 2),.binary .multiply .next .a .d,
   .binary .add .c .c .next,.load .pc .c,.literal .d (word (width cfg) 1),
   .binary .add .c .c .d,.load .fuel .c]

def read (cfg : Layout) : Program cfg := .sequence (.readBase .c) (.core (body cfg))
def select (cfg : Layout) : Program cfg := .sequence (read cfg) (WordHashCommonROMCounter.save cfg)
def entry (cfg : Layout) (row : Nat) : Program cfg :=
  .sequence (.core (.atom (.literal .a (word (width cfg) row)))) (select cfg)

theorem read_length (cfg : Layout) (state : State cfg) : (execute (read cfg) state).2.length=10 := by rfl
theorem select_length (cfg : Layout) (state : State cfg) : (execute (select cfg) state).2.length=14 := by rfl
theorem entry_length (cfg : Layout) (row : Nat) (state : State cfg) : (execute (entry cfg row) state).2.length=15 := by rfl

theorem sequence_state (cfg : Layout) (first second : Program cfg) (state : State cfg) :
    (execute (.sequence first second) state).1=(execute second (execute first state).1).1 := by rfl

theorem literal_state (cfg : Layout) (destination : WordHashCommonPrimitive.Register)
    (value : WordHashLookupPacket.Word (width cfg)) (state : State cfg) :
    (execute (.core (.atom (.literal destination value))) state).1=
      {state with core:=WordHashCommonPrimitive.put state.core destination value} := by rfl

theorem select_state (cfg : Layout) (state : State cfg) :
    (execute (select cfg) state).1=(execute (WordHashCommonROMCounter.save cfg) (execute (read cfg) state).1).1 :=
  sequence_state cfg (read cfg) (WordHashCommonROMCounter.save cfg) state

theorem view_base {cfg : Layout} {left right : State cfg} (h : view left=view right) : left.base=right.base :=
  congrArg View.base h

structure Read (dataWidth row : Nat) (before after : State (layout dataWidth budget)) : Prop where
  visible : view after=view before
  pc : after.core.registers .pc=before.core.memory (WordHashCommonROMDirectoryLayout.address dataWidth row 0)
  fuel : after.core.registers .fuel=before.core.memory (WordHashCommonROMDirectoryLayout.address dataWidth row 1)

theorem read_correct (dataWidth row : Nat) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (input : state.core.registers .a=word (width (layout dataWidth budget)) row) :
    Read dataWidth row state (execute (read (layout dataWidth budget)) state).1 := by
  have hd : (layout dataWidth budget).dataWidth=dataWidth := rfl
  rw [WordHashCommonMetadataMachine.execute_erasure]
  constructor <;> simp [read,run,body,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,
    WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,view,
    base,input,WordHashCommonROMFetch.multiply_words,WordHashCommonFieldGenerator.add_words,
    WordHashCommonROMDirectoryLayout.address,WordHashCommonROMDirectoryLayout.offset,
    WordHashCommonROMLayout.address,WordHashCommonLayout.past_eq,WordHashCommonLayout.heapEnd,hd,Nat.add_assoc,Nat.mul_comm]

theorem saved_packet (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (before after : State (layout dataWidth budget))
    (base : before.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (visible : view after=view before)
    (pcWord : after.core.registers .pc=word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))
    (fuelWord : after.core.registers .fuel=word (width (layout dataWidth budget)) (WordHashCommonPlanCatalogue.code key).length) :
    view (execute (WordHashCommonROMCounter.save (layout dataWidth budget)) after).1=
      view (WordHashCommonROMCounter.written dataWidth budget before
        (word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))) ∧
    ((execute (WordHashCommonROMCounter.save (layout dataWidth budget)) after).1.core.registers .fuel).val=
      (WordHashCommonPlanCatalogue.code key).length := by
  have hs:=WordHashCommonROMCounter.save_correct dataWidth budget after ((view_base visible).trans base)
  rw [pcWord] at hs
  have hv:=WordHashCommonROMCounter.written_congr dataWidth budget after before
    (word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key)) visible
  constructor
  · exact hs.trans hv
  · rw [WordHashCommonROMCounter.save_fuel,fuelWord,WordHashCommonROMDirectoryLayout.length_word]

theorem select_correct (dataWidth row : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (input : state.core.registers .a=word (width (layout dataWidth budget)) row)
    (pcWord : state.core.memory (WordHashCommonROMDirectoryLayout.address dataWidth row 0)=
      word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))
    (fuelWord : state.core.memory (WordHashCommonROMDirectoryLayout.address dataWidth row 1)=
      word (width (layout dataWidth budget)) (WordHashCommonPlanCatalogue.code key).length) :
    view (execute (select (layout dataWidth budget)) state).1=
      view (WordHashCommonROMCounter.written dataWidth budget state
        (word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))) ∧
    ((execute (select (layout dataWidth budget)) state).1.core.registers .fuel).val=
      (WordHashCommonPlanCatalogue.code key).length := by
  have hr:=read_correct dataWidth row state base input
  rw [select_state]
  exact saved_packet dataWidth key state (execute (read (layout dataWidth budget)) state).1 base
    hr.visible (hr.pc.trans pcWord) (hr.fuel.trans fuelWord)

def supplied (cfg : Layout) (row : Nat) (state : State cfg) : State cfg :=
  {state with core:=WordHashCommonPrimitive.put state.core .a (word (width cfg) row)}

theorem supplied_view (cfg : Layout) (row : Nat) (state : State cfg) : view (supplied cfg row state)=view state := by
  simp [supplied,view,WordHashCommonPrimitive.put]

theorem entry_state (cfg : Layout) (row : Nat) (state : State cfg) :
    (execute (entry cfg row) state).1=(execute (select cfg) (supplied cfg row state)).1 := by
  have hs:=sequence_state cfg (.core (.atom (.literal .a (word (width cfg) row)))) (select cfg) state
  have hl:=literal_state cfg .a (word (width cfg) row) state
  have ht:=congrArg (fun nextState : State cfg=>(execute (select cfg) nextState).1) hl
  exact hs.trans ht

theorem entry_correct (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (loaded : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory) :
    view (execute (entry (layout dataWidth budget) (WordHashCommonROMDirectoryIndex.index key)) state).1=
      view (WordHashCommonROMCounter.written dataWidth budget state
        (word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))) ∧
    ((execute (entry (layout dataWidth budget) (WordHashCommonROMDirectoryIndex.index key)) state).1.core.registers .fuel).val=
      (WordHashCommonPlanCatalogue.code key).length := by
  have words:=WordHashCommonROMDirectoryIndex.loaded_entry dataWidth key state.core.memory loaded
  have hs:=select_correct dataWidth (WordHashCommonROMDirectoryIndex.index key) key
    (supplied (layout dataWidth budget) (WordHashCommonROMDirectoryIndex.index key) state) base
    (by simp [supplied,WordHashCommonPrimitive.put]) words.1 words.2
  rw [entry_state]
  exact ⟨hs.1.trans (WordHashCommonROMCounter.written_congr dataWidth budget _ _ _
    (supplied_view _ _ state)),hs.2⟩

end DynamicLexBFS.WordHashCommonROMDirectoryReader
