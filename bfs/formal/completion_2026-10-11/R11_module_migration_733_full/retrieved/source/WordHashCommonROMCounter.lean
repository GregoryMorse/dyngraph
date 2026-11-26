module
public import WordHashCommonROMPrimitiveStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMCounter
open WordHashLookupPacket (word)
open WordHashCommonLayout (Layout width privateWords)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State Program execute run)
open WordHashCommonROMObservation (View view)

def save (cfg : Layout) : Program cfg :=
  .sequence (.readBase .c) (.core (WordHashCommonPrimitive.block
    [.literal .d (word (width cfg) (privateWords cfg+WordHashCommonROMFetch.headerOffset)),
     .binary .add .c .c .d,.store .c .pc]))

def start (cfg : Layout) (pc : Nat) : Program cfg :=
  .sequence (.core (.atom (.literal .pc (word (width cfg) pc)))) (save cfg)

def advance (cfg : Layout) : Program cfg :=
  .sequence (.core (WordHashCommonPrimitive.block
    [.literal .next (word (width cfg) 1),.binary .add .pc .pc .next])) (save cfg)

def written (dataWidth reserved : Nat) (state : State (layout dataWidth reserved))
    (pc : WordHashLookupPacket.Word (width (layout dataWidth reserved))) : State (layout dataWidth reserved) :=
  {state with core:={state.core with memory:=(WordHashCommonRAM.write (layout:=layout dataWidth reserved) state.core.memory
    (WordHashCommonROMFetch.headerAddress dataWidth reserved) pc)}}

theorem save_length (cfg : Layout) (state : State cfg) : (execute (save cfg) state).2.length=4 := by rfl
theorem start_length (cfg : Layout) (pc : Nat) (state : State cfg) : (execute (start cfg pc) state).2.length=5 := by rfl
theorem advance_length (cfg : Layout) (state : State cfg) : (execute (advance cfg) state).2.length=6 := by rfl

theorem header_sum (dataWidth reserved : Nat) :
    WordHashCommonWord.add (word (width (layout dataWidth reserved)) (2^dataWidth))
      (word (width (layout dataWidth reserved))
        (privateWords (layout dataWidth reserved)+WordHashCommonROMFetch.headerOffset))=
      WordHashCommonROMFetch.headerAddress dataWidth reserved := by
  rw [WordHashCommonFieldGenerator.add_words]
  simp only [WordHashCommonROMFetch.headerAddress,WordHashCommonROMLayout.address,
    WordHashCommonLayout.past_eq,WordHashCommonLayout.heapEnd,layout,Nat.add_assoc]

theorem save_correct (dataWidth reserved : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth)) :
    view (execute (save (layout dataWidth reserved)) state).1=
      view (written dataWidth reserved state (state.core.registers .pc)) := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [save,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,view,written,base,header_sum]

theorem save_pc (cfg : Layout) (state : State cfg) :
    (execute (save cfg) state).1.core.registers .pc=state.core.registers .pc := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [save,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem save_fuel (cfg : Layout) (state : State cfg) :
    (execute (save cfg) state).1.core.registers .fuel=state.core.registers .fuel := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [save,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem advance_fuel (cfg : Layout) (state : State cfg) :
    (execute (advance cfg) state).1.core.registers .fuel=state.core.registers .fuel := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [advance,save,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem written_congr (dataWidth reserved : Nat) (left right : State (layout dataWidth reserved))
    (pc : WordHashLookupPacket.Word (width (layout dataWidth reserved))) (same : view left=view right) :
    view (written dataWidth reserved left pc)=view (written dataWidth reserved right pc) :=
  congrArg (fun observed : View (layout dataWidth reserved)=>
    {observed with memory:=(WordHashCommonRAM.write (layout:=layout dataWidth reserved) observed.memory
      (WordHashCommonROMFetch.headerAddress dataWidth reserved) pc)}) same

theorem start_correct (dataWidth reserved pc : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth)) :
    view (execute (start (layout dataWidth reserved) pc) state).1=
      view (written dataWidth reserved state (word (width (layout dataWidth reserved)) pc)) ∧
    (execute (start (layout dataWidth reserved) pc) state).1.core.registers .pc=
      word (width (layout dataWidth reserved)) pc ∧
    (execute (start (layout dataWidth reserved) pc) state).1.core.registers .fuel=state.core.registers .fuel := by
  have hs:=save_correct dataWidth reserved
    {state with core:=WordHashCommonPrimitive.put state.core .pc (word (width (layout dataWidth reserved)) pc)} base
  have hp:=save_pc (layout dataWidth reserved)
    {state with core:=WordHashCommonPrimitive.put state.core .pc (word (width (layout dataWidth reserved)) pc)}
  have hf:=save_fuel (layout dataWidth reserved)
    {state with core:=WordHashCommonPrimitive.put state.core .pc (word (width (layout dataWidth reserved)) pc)}
  simpa [start,execute,WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.execute,
    WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,written,view] using And.intro hs (And.intro hp hf)

theorem advance_correct (dataWidth reserved pc : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (counter : state.core.registers .pc=word (width (layout dataWidth reserved)) pc) :
    view (execute (advance (layout dataWidth reserved)) state).1=
      view (written dataWidth reserved state (word (width (layout dataWidth reserved)) (pc+1))) ∧
    (execute (advance (layout dataWidth reserved)) state).1.core.registers .pc=
      word (width (layout dataWidth reserved)) (pc+1) ∧
    (execute (advance (layout dataWidth reserved)) state).1.core.registers .fuel=state.core.registers .fuel := by
  have hd : (layout dataWidth reserved).dataWidth=dataWidth := rfl
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [advance,save,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,view,written,counter,
    WordHashCommonFieldGenerator.add_words,base,WordHashCommonROMFetch.headerAddress,
    WordHashCommonROMLayout.address,WordHashCommonLayout.past_eq,WordHashCommonLayout.heapEnd,hd,Nat.add_assoc]

theorem written_pc (dataWidth reserved : Nat) (state : State (layout dataWidth reserved))
    (pc : WordHashLookupPacket.Word (width (layout dataWidth reserved))) :
    (written dataWidth reserved state pc).core.memory (WordHashCommonROMFetch.headerAddress dataWidth reserved)=pc := by
  simp only [written,WordHashCommonRAM.write,ite_true]

theorem header_ne_code (dataWidth pc field : Nat)
    (hp : pc<WordHashCommonPlanCatalogue.capacity) (hf : field<6) :
    WordHashCommonROMInstall.codeAddress dataWidth budget pc field≠WordHashCommonROMFetch.headerAddress dataWidth budget := by
  have small : 6*pc+field<WordHashCommonROMFetch.headerOffset := by
    dsimp only [WordHashCommonROMFetch.headerOffset]
    omega
  have room:=Nat.lt_trans small WordHashCommonROMFetch.header_room
  intro same
  have h:=WordHashCommonROMLayout.address_injective dataWidth budget (6*pc+field)
    WordHashCommonROMFetch.headerOffset room WordHashCommonROMFetch.header_room same
  omega

theorem written_loaded (dataWidth pc : Nat) (op : WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth budget)) (value : WordHashLookupPacket.Word (width (layout dataWidth budget)))
    (hp : pc<WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth budget state.core.memory pc op) :
    WordHashCommonROMInstall.Loaded dataWidth budget (written dataWidth budget state value).core.memory pc op := by
  intro field hf
  change WordHashCommonRAM.write (layout:=layout dataWidth budget) state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget) value
    (WordHashCommonROMInstall.codeAddress dataWidth budget pc field)=_
  rw [WordHashCommonRAM.write_other (layout:=layout dataWidth budget) _ _ _ _ (header_ne_code dataWidth pc field hp hf)]
  exact loaded field hf

theorem written_rep (dataWidth : Nat) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (value : WordHashLookupPacket.Word (width (layout dataWidth budget))) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (written dataWidth budget state value).core.memory logical :=
  WordHashCommonROMLayout.write_rep dataWidth budget WordHashCommonROMFetch.headerOffset
    WordHashCommonROMFetch.header_room state.core.memory logical h value

theorem written_image (dataWidth pc : Nat) (ops : List WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth budget)) (value : WordHashLookupPacket.Word (width (layout dataWidth budget)))
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (written dataWidth budget state value).core.memory pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.length_cons] at room
    exact ⟨written_loaded dataWidth pc op state value (by omega) loaded.1,
      ih (pc+1) (by omega) loaded.2⟩

theorem start_loaded (dataWidth initialPC imagePC : Nat) (ops : List WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (room : imagePC+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory imagePC ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget
      (execute (start (layout dataWidth budget) initialPC) state).1.core.memory imagePC ops := by
  have hs:=start_correct dataWidth budget initialPC state base
  have hm:=congrArg (View.memory) hs.1
  change (execute (start (layout dataWidth budget) initialPC) state).1.core.memory=
    (written dataWidth budget state (word (width (layout dataWidth budget)) initialPC)).core.memory at hm
  rw [hm]
  exact written_image dataWidth imagePC ops state _ room loaded

theorem configured_metadata (dataWidth reserved pc : Nat) (ops : List WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth reserved)) :
    (WordHashCommonROMInitialize.configure dataWidth reserved pc ops state).1.base=
      word (width (layout dataWidth reserved)) (2^dataWidth) ∧
    (WordHashCommonROMInitialize.configure dataWidth reserved pc ops state).1.mask=
      word (width (layout dataWidth reserved)) (2^dataWidth-1) := by
  have hc:=WordHashCommonMetadataMachine.initialized (layout dataWidth reserved) state
  have hi:=WordHashCommonROMInitialize.image_correct dataWidth reserved pc ops
    (WordHashCommonMetadataMachine.start (layout dataWidth reserved) state).1 hc.2.1 hc.2.2.1
  unfold WordHashCommonROMInitialize.configure
  exact ⟨hi.2.1.trans hc.2.1,hi.2.2.trans hc.2.2.1⟩

theorem actual_start_loaded (dataWidth pc : Nat) (state : State (layout dataWidth budget)) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget
      (execute (start (layout dataWidth budget) pc) (WordHashCommonROMInitialize.profile dataWidth state).1).1.core.memory
      0 WordHashCommonROMInstall.nativeCode := by
  have hb:=(configured_metadata dataWidth budget 0 WordHashCommonROMInstall.nativeCode state).1
  have room : 0+WordHashCommonROMInstall.nativeCode.length≤WordHashCommonPlanCatalogue.capacity := by
    have h:=WordHashCommonROMInstall.nativeCode_length
    omega
  exact start_loaded dataWidth pc 0 WordHashCommonROMInstall.nativeCode
    (WordHashCommonROMInitialize.profile dataWidth state).1 hb room
    (WordHashCommonROMInitialize.initialized_loaded dataWidth state)

end DynamicLexBFS.WordHashCommonROMCounter
