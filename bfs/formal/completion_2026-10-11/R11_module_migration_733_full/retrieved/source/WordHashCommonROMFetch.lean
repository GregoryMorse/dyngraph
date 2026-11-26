module
public import WordHashCommonROMObservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMFetch
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width privateWords)
open WordHashCommonROMLayout (layout)
open WordHashCommonMetadataMachine (State Program execute run)

def headerOffset : Nat := 6*WordHashCommonPlanCatalogue.capacity

theorem header_room : headerOffset<WordHashCommonROMLayout.budget := by
  have generic (capacity : Nat) : 6*capacity<6*capacity+128 := by omega
  exact generic WordHashCommonPlanCatalogue.capacity

def headerAddress (dataWidth reserved : Nat) : Word (width (layout dataWidth reserved)) :=
  WordHashCommonROMLayout.address dataWidth reserved headerOffset

def body (cfg : WordHashCommonLayout.Layout) : WordHashCommonPrimitive.Program cfg :=
  WordHashCommonPrimitive.block [
    .literal .d (word (width cfg) (privateWords cfg)),.binary .add .c .c .d,
    .literal .d (word (width cfg) headerOffset),.binary .add .next .c .d,.load .pc .next,
    .literal .d (word (width cfg) 6),.binary .multiply .next .pc .d,.binary .add .c .c .next,
    .literal .d (word (width cfg) 0),.binary .add .next .c .d,.load .tag .next,
    .literal .d (word (width cfg) 1),.binary .add .next .c .d,.load .a .next,
    .literal .d (word (width cfg) 2),.binary .add .next .c .d,.load .b .next]

def program (cfg : WordHashCommonLayout.Layout) : Program cfg := .sequence (.readBase .c) (.core (body cfg))

theorem fetch_length (cfg : WordHashCommonLayout.Layout) (state : State cfg) :
    (execute (program cfg) state).2.length=18 := by
  rfl

theorem multiply_words (cfg : WordHashCommonLayout.Layout) (left right : Nat) :
    WordHashCommonWord.multiply (word (width cfg) left) (word (width cfg) right)=word (width cfg) (left*right) := by
  apply Fin.ext
  simp only [WordHashCommonWord.multiply,word,Nat.mul_mod,Nat.mod_mod]

theorem base_address (dataWidth reserved : Nat) :
    WordHashCommonWord.add (word (width (layout dataWidth reserved)) (2^dataWidth))
      (word (width (layout dataWidth reserved)) (privateWords (layout dataWidth reserved)))=
        word (width (layout dataWidth reserved)) (WordHashCommonLayout.past (layout dataWidth reserved)) := by
  rw [WordHashCommonFieldGenerator.add_words,WordHashCommonLayout.past_eq]
  rfl

theorem header_address (dataWidth reserved : Nat) :
    WordHashCommonWord.add (word (width (layout dataWidth reserved)) (WordHashCommonLayout.past (layout dataWidth reserved)))
      (word (width (layout dataWidth reserved)) headerOffset)=headerAddress dataWidth reserved :=
  WordHashCommonFieldGenerator.add_words _ _ _

theorem field_address (dataWidth reserved pc field : Nat) :
    WordHashCommonWord.add (word (width (layout dataWidth reserved)) (WordHashCommonLayout.past (layout dataWidth reserved)+6*pc))
      (word (width (layout dataWidth reserved)) field)=WordHashCommonROMInstall.codeAddress dataWidth reserved pc field := by
  rw [WordHashCommonFieldGenerator.add_words]
  simp only [WordHashCommonROMInstall.codeAddress,WordHashCommonROMLayout.address,Nat.add_assoc]

structure Facts (dataWidth reserved pc : Nat) (before after : State (layout dataWidth reserved)) : Prop where
  visible : WordHashCommonROMObservation.view after=WordHashCommonROMObservation.view before
  storedPC : after.core.registers .pc=word (width (layout dataWidth reserved)) pc
  tag : after.core.registers .tag=before.core.memory (WordHashCommonROMInstall.codeAddress dataWidth reserved pc 0)
  target : after.core.registers .a=before.core.memory (WordHashCommonROMInstall.codeAddress dataWidth reserved pc 1)
  literal : after.core.registers .b=before.core.memory (WordHashCommonROMInstall.codeAddress dataWidth reserved pc 2)

theorem fetch_correct (dataWidth reserved pc : Nat) (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (stored : state.core.memory (headerAddress dataWidth reserved)=word (width (layout dataWidth reserved)) pc) :
    Facts dataWidth reserved pc state (execute (program (layout dataWidth reserved)) state).1 := by
  have hs : state.core.memory (word (width (layout dataWidth reserved))
      (2^dataWidth+(privateWords (layout dataWidth reserved)+headerOffset)))=
      word (width (layout dataWidth reserved)) pc := by
    simpa only [headerAddress,WordHashCommonROMLayout.address,WordHashCommonLayout.past_eq,
      WordHashCommonLayout.heapEnd,layout,Nat.add_assoc] using stored
  have hd : (layout dataWidth reserved).dataWidth=dataWidth := rfl
  rw [WordHashCommonMetadataMachine.execute_erasure]
  constructor <;>
    simp [program,run,body,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
      WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,WordHashCommonROMObservation.view,
      base,multiply_words,WordHashCommonFieldGenerator.add_words,
      WordHashCommonROMInstall.codeAddress,WordHashCommonROMLayout.address,
      WordHashCommonLayout.past_eq,WordHashCommonLayout.heapEnd,hd,hs,Nat.add_assoc,Nat.mul_comm]

end DynamicLexBFS.WordHashCommonROMFetch
