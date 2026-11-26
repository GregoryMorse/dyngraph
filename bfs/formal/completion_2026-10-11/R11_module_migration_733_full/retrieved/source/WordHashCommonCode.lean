module
public import WordHashCommonRAM

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonCode
open WordHashLookupPacket (Word word word_value)
open WordHashCommonLayout (Layout width codeAddress registerAddress controlAddress)
open WordHashCommonRAM (Memory Typed Rep data control scratch write)

structure Fields (layout : Layout) where
  tag : Word (width layout)
  a : Word (width layout)
  b : Word (width layout)
  c : Word (width layout)
  d : Word (width layout)
  next : Word (width layout)

def pack (layout : Layout) (tag : Nat) (a b c d next : Word (width layout)) : Fields layout :=
  ⟨word (width layout) tag,a,b,c,d,next⟩

def encode (layout : Layout) : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth → Fields layout
  | .halt => pack layout 0 (word _ 0) (word _ 0) (word _ 0) (word _ 0) (word _ 0)
  | .expression instruction next => match instruction with
    | .literal destination value => pack layout 1 (scratch layout destination) (data layout value) (word _ 0) (word _ 0) (control layout next)
    | .register destination location => pack layout 2 (scratch layout destination) (registerAddress layout location) (word _ 0) (word _ 0) (control layout next)
    | .binary operation destination left right =>
      pack layout (match operation with | .add => 3 | .subtract => 4 | .multiply => 5)
        (scratch layout destination) (scratch layout left) (scratch layout right)
        (word _ (2^layout.dataWidth-1)) (control layout next)
    | .load destination address => pack layout 6 (scratch layout destination) (scratch layout address) (word _ 0) (word _ 0) (control layout next)
  | .assign location next => pack layout 7 (registerAddress layout location) (scratch layout 0) (word _ 0) (word _ 0) (control layout next)
  | .store next => pack layout 8 (scratch layout 0) (scratch layout 1) (word _ 0) (word _ 0) (control layout next)
  | .jump next => pack layout 9 (word _ 0) (word _ 0) (word _ 0) (word _ 0) (control layout next)
  | .branch comparison yes no =>
    pack layout (match comparison with | .equal => 10 | .less => 11)
      (scratch layout 0) (scratch layout 1) (control layout yes) (control layout no) (word _ 0)

theorem small_value (layout : Layout) (value : Nat) (h : value<79) : (word (width layout) value).val=value := by
  apply word_value
  have hf:=WordHashCommonLayout.fits layout
  rw [WordHashCommonLayout.past_eq] at hf
  unfold WordHashCommonLayout.privateWords at hf
  omega

structure Loaded (layout : Layout) (memory : Memory layout) (pc : Nat)
    (cell : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth) : Prop where
  tag : memory (codeAddress layout pc 0)=(encode layout cell).tag
  a : memory (codeAddress layout pc 1)=(encode layout cell).a
  b : memory (codeAddress layout pc 2)=(encode layout cell).b
  c : memory (codeAddress layout pc 3)=(encode layout cell).c
  d : memory (codeAddress layout pc 4)=(encode layout cell).d
  next : memory (codeAddress layout pc 5)=(encode layout cell).next

-- Address arithmetic is carried out in the SAME common words as payloads.
def fetchAddress (layout : Layout) (pc : Word (width layout)) (field : Nat) : Word (width layout) :=
  WordHashCommonWord.add (word _ (WordHashCommonLayout.codeBase layout))
    (WordHashCommonWord.add (WordHashCommonWord.multiply (word _ 6) pc) (word _ field))

theorem fetch_address (layout : Layout) (pc : Word (width layout)) (field : Nat)
    (hp : pc.val<layout.length) (hf : field<6) : fetchAddress layout pc field=codeAddress layout pc.val field := by
  have hb:=WordHashCommonLayout.fits layout
  unfold WordHashCommonLayout.past WordHashCommonLayout.controlBase WordHashCommonLayout.scratchBase
    WordHashCommonLayout.registerBase at hb
  have hcode : WordHashCommonLayout.codeBase layout+6*pc.val+field<2^(width layout) := by omega
  have hbase:=word_value (width layout) (WordHashCommonLayout.codeBase layout) (by omega)
  have hfield:=small_value layout field (by omega)
  have hsix:=small_value layout 6 (by decide)
  have hmul:=word_value (width layout) (6*pc.val) (by omega)
  have hadd:=word_value (width layout) (6*pc.val+field) (by omega)
  simp only [fetchAddress,WordHashCommonWord.add,WordHashCommonWord.multiply,hbase,hfield,hsix,hmul,hadd,codeAddress,Nat.add_assoc]

def bitAnd {wordWidth : Nat} (left right : Word wordWidth) : Word wordWidth := word wordWidth (left.val &&& right.val)

theorem bitAnd_mask (layout : Layout) (value : Word (width layout)) :
    bitAnd value (word _ (2^layout.dataWidth-1))=WordHashCommonWord.mask layout.dataWidth value := by
  have hm : 2^layout.dataWidth-1<2^(width layout) := by
    have hp:=Nat.two_pow_pos layout.dataWidth
    have h:=WordHashCommonWord.power_mono (WordHashCommonLayout.data_width layout)
    omega
  simp only [bitAnd,WordHashCommonWord.mask,word_value _ _ hm]

-- This procedure reads encoded words from shared RAM. It does not call the
-- typed ROM, its decoder, or the old expression executor.
def step (layout : Layout) (memory : Memory layout) : Memory layout :=
  let pc:=memory (controlAddress layout 0)
  let fetch:=fun field=>memory (fetchAddress layout pc field)
  let tag:=(fetch 0).val
  let a:=fetch 1
  let b:=fetch 2
  let c:=fetch 3
  let d:=fetch 4
  let next:=fetch 5
  let finish:=fun memory=>write memory (controlAddress layout 0) next
  if tag=1 then finish (write memory a b)
  else if tag=2 then finish (write memory a (memory b))
  else if tag=3 then finish (write memory a (bitAnd (WordHashCommonWord.add (memory b) (memory c)) d))
  else if tag=4 then finish (write memory a (bitAnd (WordHashCommonWord.subtract (memory b) (memory c)) d))
  else if tag=5 then finish (write memory a (bitAnd (WordHashCommonWord.multiply (memory b) (memory c)) d))
  else if tag=6 then finish (write memory a (memory (memory b)))
  else if tag=7 then finish (write memory a (memory b))
  else if tag=8 then finish (write memory (memory a) (memory b))
  else if tag=9 then finish memory
  else if tag=10 then write memory (controlAddress layout 0) (if (memory a).val=(memory b).val then c else d)
  else if tag=11 then write memory (controlAddress layout 0) (if (memory a).val<(memory b).val then c else d)
  else memory

theorem fetch_read {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (field : Nat) (hf : field<6) :
    memory (fetchAddress layout (memory (controlAddress layout 0)) field)=memory (codeAddress layout state.pc.val field) := by
  have hp : (memory (controlAddress layout 0)).val=state.pc.val := congrArg (fun value : Word (width layout)=>value.val) h.pc
  rw [fetch_address layout _ field (by rw [hp];exact active) hf,hp]

theorem jump_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.jump next)) :
    Rep layout (step layout memory) {state with pc:=next} := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hs : step layout memory=write memory (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,hn,encode,pack,small_value layout 9 (by decide)]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc h next

theorem halt_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (loaded : Loaded layout memory state.pc.val .halt) :
    Rep layout (step layout memory) state := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have hs : step layout memory=memory := by
    simp only [step,ht,encode,pack,small_value layout 0 (by decide)]
    rfl
  rw [hs]
  exact h

end DynamicLexBFS.WordHashCommonCode
