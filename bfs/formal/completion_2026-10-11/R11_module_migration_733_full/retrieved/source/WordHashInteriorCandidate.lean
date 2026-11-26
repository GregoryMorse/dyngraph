module
public import WordHashInteriorFrame
public import WordHashErasedProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorCandidate
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashCallerIR (Location)
open WordHashFlatCaller (Store)

def scratch : List Location := [.argument .start,.argument .capacity,.argument .initialized,
  .argument .live,.parameter .bits,.parameter .salt]

def saveCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.push (.register (.parameter .salt)),.push (.register (.parameter .bits)),
   .push (.register (.argument .live)),.push (.register (.argument .initialized)),
   .push (.register (.argument .capacity)),.push (.register (.argument .start))]

def restoreCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.pop .address,.write (.argument .start) (.saved .address),
   .pop .address,.write (.argument .capacity) (.saved .address),
   .pop .address,.write (.argument .initialized) (.saved .address),
   .pop .address,.write (.argument .live) (.saved .address),
   .pop .address,.write (.parameter .bits) (.saved .address),
   .pop .address,.write (.parameter .salt) (.saved .address)]

theorem saved_words {width : Nat} (state : StackState width) :
    WordHashInteriorUnlinkCost.run saveCode state={state with words:=scratch.map state.store.registers++state.words} := rfl

theorem store_ext {width : Nat} (left right : Store width)
    (hr : left.registers=right.registers) (hh : left.heap=right.heap) : left=right := by
  cases left;cases right;cases hr;cases hh;rfl

theorem restored {width : Nat} (original tail : StackState width)
    (hs : tail.words=scratch.map original.store.registers++original.words)
    (hu : ∀ location,location∉scratch → tail.store.registers location=original.store.registers location)
    (hh : tail.store.heap=original.store.heap) :
    let out:=WordHashInteriorUnlinkCost.run restoreCode tail
    out.store=original.store ∧ out.words=original.words := by
  have hw : tail.words=[original.store.registers (.argument .start),original.store.registers (.argument .capacity),
    original.store.registers (.argument .initialized),original.store.registers (.argument .live),
    original.store.registers (.parameter .bits),original.store.registers (.parameter .salt)]++original.words := hs
  constructor
  · apply store_ext
    · funext location
      simp only [restoreCode,WordHashInteriorUnlinkCost.run,WordHashInteriorUnlinkCost.execute,hw,
        List.cons_append,List.nil_append,WordHashInteriorUnlinkCost.read,
        WordHashInteriorUnlinkCost.savedGet,WordHashInteriorUnlinkCost.savedPut,
        WordHashFlatCaller.write,WordHashCallerLayout.write]
      by_cases hm : location∈scratch
      · simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with h|h|h|h|h|h <;> subst location <;> rfl
      · have h:=hu location hm
        simp only [scratch,List.mem_cons,not_or] at hm
        simp_all only [ite_false]
    · simpa only [restoreCode,WordHashInteriorUnlinkCost.run,WordHashInteriorUnlinkCost.execute,hw,
        List.cons_append,List.nil_append,WordHashFlatCaller.write] using hh
  · simp only [restoreCode,WordHashInteriorUnlinkCost.run,WordHashInteriorUnlinkCost.execute,hw,
      List.cons_append,List.nil_append]

inductive Instruction where
  | inputBits | inputRaw | clear | installBits | half | twice | odd | capacity | accept

def execute {width : Nat} (bits raw : Word width) : Instruction → Store width → Store width
  | .inputBits,state => WordHashFlatCaller.write state (.argument .start) bits
  | .inputRaw,state => WordHashFlatCaller.write state (.argument .capacity) raw
  | .clear,state => WordHashFlatCaller.write state (.argument .live) (word width 0)
  | .installBits,state => WordHashFlatCaller.write state (.parameter .bits) (state.registers (.argument .start))
  | .half,state => WordHashFlatCaller.write state (.argument .capacity) (word width ((state.registers (.argument .capacity)).val/2))
  | .twice,state => WordHashFlatCaller.write state (.parameter .salt) (word width (2*(state.registers (.argument .capacity)).val))
  | .odd,state => WordHashFlatCaller.write state (.parameter .salt) (word width ((state.registers (.parameter .salt)).val+1))
  | .capacity,state => WordHashFlatCaller.write state (.argument .initialized)
      (word width ((word width 1).val*2^(state.registers (.argument .start)).val))
  | .accept,state => WordHashFlatCaller.write state (.argument .live) (word width 1)

def instructionWork : Instruction → Nat
  | .inputBits | .inputRaw | .clear | .installBits | .accept => 2
  | .half | .twice | .odd | .capacity => 4

def run {width : Nat} (bits raw : Word width) : List Instruction → Store width → Store width
  | [],state => state
  | head::rest,state => run bits raw rest (execute bits raw head state)

def charged {width : Nat} (bits raw : Word width) : List Instruction → Store width → Store width × Nat
  | [],state => (state,1)
  | head::rest,state =>
    let tail:=charged bits raw rest (execute bits raw head state)
    (tail.1,instructionWork head+tail.2+1)

theorem run_erasure {width : Nat} (bits raw : Word width) (code : List Instruction) (state : Store width) :
    run bits raw code state=(charged bits raw code state).1 := by
  induction code generalizing state with
  | nil => rfl
  | cons head rest ih => simp only [run,charged,ih]

theorem instruction_untouched {width : Nat} (bits raw : Word width) (instruction : Instruction) (state : Store width)
    (location : Location) (hn : location∉scratch) :
    (execute bits raw instruction state).registers location=state.registers location := by
  simp only [scratch,List.mem_cons,not_or] at hn
  cases instruction <;> simp_all only [execute,WordHashFlatCaller.write,WordHashCallerLayout.write,ite_false]

theorem run_untouched {width : Nat} (bits raw : Word width) (code : List Instruction) (state : Store width)
    (location : Location) (hn : location∉scratch) :
    (run bits raw code state).registers location=state.registers location := by
  induction code generalizing state with
  | nil => rfl
  | cons head rest ih => simp only [run,ih,instruction_untouched bits raw head state location hn]

theorem run_heap {width : Nat} (bits raw : Word width) (code : List Instruction) (state : Store width) :
    (run bits raw code state).heap=state.heap := by
  induction code generalizing state with
  | nil => rfl
  | cons head rest ih => rw [run,ih];cases head <;> rfl

def inputCode : List Instruction := [.inputBits,.inputRaw,.clear]
def bodyCode : List Instruction := [.installBits,.half,.twice,.odd,.capacity,.accept]

def valid {width : Nat} (state : Store width) : Bool :=
  decide ((word width 1).val<(state.registers (.argument .start)).val) &&
    decide ((state.registers (.argument .start)).val<(word width width).val)

theorem width_bound (width : Nat) : width<2^width := by
  induction width with
  | zero => decide
  | succ width ih => rw [Nat.pow_succ];have h:=Nat.two_pow_pos width;omega

theorem guard {width : Nat} (bits raw : Word width) (state : Store width) :
    valid (run bits raw inputCode state)=decide (2≤bits.val ∧ bits.val<width) := by
  have hw:=word_value width width (width_bound width)
  by_cases hp : 0<width
  · have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
    by_cases hlo : 1<bits.val <;> by_cases hhi : bits.val<width <;>
      simp [valid,inputCode,run,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,hw,h1,hlo,hhi] <;> omega
  · have hz : width=0 := by omega
    subst width
    simp [valid,inputCode,run,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,word]

def compute {width : Nat} (bits raw : Word width) (state : Store width) : Store width :=
  let loaded:=run bits raw inputCode state
  if valid loaded then run bits raw bodyCode loaded else loaded

def view {width : Nat} (state : Store width) : Option (WordHashResidentProducer.Made width) :=
  if (state.registers (.argument .live)).val=1 then
    some (⟨state.registers (.parameter .bits),state.registers (.parameter .salt)⟩,state.registers (.argument .initialized))
  else none

theorem compute_result {width : Nat} (bits raw : Word width) (state : Store width) :
    view (compute bits raw state)=WordHashErasedProducer.candidate bits raw := by
  simp only [compute,guard,WordHashErasedProducer.candidate]
  by_cases h : 2≤bits.val ∧ bits.val<width
  · have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
    simp [h,view,inputCode,bodyCode,run,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,h1]
  · have h0:=word_value width 0 (Nat.two_pow_pos width)
    simp [h,view,inputCode,run,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,h0]

theorem compute_untouched {width : Nat} (bits raw : Word width) (state : Store width) (location : Location) (hn : location∉scratch) :
    (compute bits raw state).registers location=state.registers location := by
  unfold compute
  dsimp only
  split <;> simp only [run_untouched bits raw _ _ location hn]

theorem compute_heap {width : Nat} (bits raw : Word width) (state : Store width) : (compute bits raw state).heap=state.heap := by
  unfold compute
  dsimp only
  split <;> simp only [run_heap]

def computeProfile {width : Nat} (bits raw : Word width) (state : Store width) : Store width × Nat :=
  let loaded:=charged bits raw inputCode state
  let out:=if valid loaded.1 then charged bits raw bodyCode loaded.1 else (loaded.1,0)
  let viewWork:=if (out.1.registers (.argument .live)).val=1 then 10 else 5
  (out.1,loaded.2+8+out.2+viewWork+1)

theorem compute_erasure {width : Nat} (bits raw : Word width) (state : Store width) :
    compute bits raw state=(computeProfile bits raw state).1 := by
  simp only [compute,computeProfile,←run_erasure]
  split <;> rfl

theorem compute_work {width : Nat} (bits raw : Word width) (state : Store width) : (computeProfile bits raw state).2≤56 := by
  unfold computeProfile
  have hi : (charged bits raw inputCode state).2=10 := rfl
  have hb : ∀ s : Store width,(charged bits raw bodyCode s).2=27 := by intro s;rfl
  dsimp only
  split <;> split <;> simp only [hi,hb] <;> omega

def raw {width : Nat} (bits seed : Word width) (state : StackState width) : StackState width × Option (WordHashResidentProducer.Made width) :=
  let saved:=WordHashInteriorUnlinkCost.run saveCode state
  let computed:={saved with store:=compute bits seed saved.store}
  let result:=view computed.store
  (WordHashInteriorUnlinkCost.run restoreCode computed,result)

def profile {width : Nat} (bits seed : Word width) (state : StackState width) : (StackState width × Option (WordHashResidentProducer.Made width)) × Nat :=
  let saved:=WordHashInteriorUnlinkCost.charged saveCode state
  let computed:=computeProfile bits seed saved.1.store
  let result:=view computed.1
  let out:=WordHashInteriorUnlinkCost.charged restoreCode {saved.1 with store:=computed.1}
  ((out.1,result),saved.2+computed.2+out.2+2)

theorem erasure {width : Nat} (bits seed : Word width) (state : StackState width) : raw bits seed state=(profile bits seed state).1 := by
  simp only [raw,profile,←WordHashInteriorUnlinkCost.run_erasure,←compute_erasure]

theorem result {width : Nat} (bits seed : Word width) (state : StackState width) : (raw bits seed state).2=WordHashErasedProducer.candidate bits seed :=
  compute_result bits seed _

theorem restored_state {width : Nat} (bits seed : Word width) (state : StackState width) :
    (raw bits seed state).1.store=state.store ∧ (raw bits seed state).1.words=state.words := by
  let tail:={(WordHashInteriorUnlinkCost.run saveCode state) with store:=compute bits seed (WordHashInteriorUnlinkCost.run saveCode state).store}
  have hs : tail.words=scratch.map state.store.registers++state.words := by
    dsimp only [tail]
    rw [saved_words]
  have hu : ∀ location,location∉scratch → tail.store.registers location=state.store.registers location := by
    intro location hn
    change (compute bits seed (WordHashInteriorUnlinkCost.run saveCode state).store).registers location=_
    rw [compute_untouched bits seed _ location hn,saved_words]
  have hh : tail.store.heap=state.store.heap := by
    change (compute bits seed (WordHashInteriorUnlinkCost.run saveCode state).store).heap=_
    rw [compute_heap,saved_words]
  exact restored state tail hs hu hh

theorem store {width : Nat} (bits seed : Word width) (state : StackState width) : (raw bits seed state).1.store=state.store := (restored_state bits seed state).1
theorem words {width : Nat} (bits seed : Word width) (state : StackState width) : (raw bits seed state).1.words=state.words := (restored_state bits seed state).2

theorem work {width : Nat} (bits seed : Word width) (state : StackState width) : (profile bits seed state).2≤160 := by
  have hs:=WordHashInteriorUnlinkCost.work_bound saveCode state
  have hr : ∀ s : StackState width,(WordHashInteriorUnlinkCost.charged restoreCode s).2≤55 := by
    intro s
    exact WordHashInteriorUnlinkCost.work_bound restoreCode s
  have hb : WordHashInteriorUnlinkCost.bound saveCode=25 := rfl
  rw [hb] at hs
  unfold profile
  have hc:=compute_work bits seed (WordHashInteriorUnlinkCost.charged saveCode state).1.store
  have ht:=hr {(WordHashInteriorUnlinkCost.charged saveCode state).1 with store:=(computeProfile bits seed (WordHashInteriorUnlinkCost.charged saveCode state).1.store).1}
  dsimp only at ht
  dsimp only
  omega

def produceRaw {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :=
  match WordHashErasedProducer.select heap frame with
  | none => (state,none)
  | some bits => raw bits seed state

def produceProfile {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :=
  let selected:=WordHashResidentProducer.select heap frame
  match selected.1 with
  | none => ((state,none),selected.2+2)
  | some bits =>
    let candidate:=profile bits seed state
    (candidate.1,selected.2+candidate.2+4)

theorem produce_erasure {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    produceRaw heap frame seed state=(produceProfile heap frame seed state).1 := by
  simp only [produceRaw,produceProfile,←WordHashErasedProducer.select_erasure,←erasure]
  split <;> rfl

theorem produce_result {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).2=WordHashErasedProducer.produce heap frame seed := by
  simp only [produceRaw,WordHashErasedProducer.produce]
  split <;> simp_all only [result]

theorem produce_store {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).1.store=state.store := by unfold produceRaw;split <;> simp only [store]

theorem produce_words {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).1.words=state.words := by unfold produceRaw;split <;> simp only [words]

theorem produce_work {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceProfile heap frame seed state).2≤32*(WordHashResidentProducer.produce heap frame seed).2 := by
  unfold produceProfile WordHashResidentProducer.produce
  dsimp only
  split
  · simp_all only []
    omega
  · rename_i bits hbits
    simp_all only []
    have hc:=work bits seed state
    have hm : 8≤(WordHashResidentProducer.candidate bits seed).2 := by
      unfold WordHashResidentProducer.candidate
      split <;> dsimp only <;> omega
    omega

end DynamicLexBFS.WordHashInteriorCandidate
