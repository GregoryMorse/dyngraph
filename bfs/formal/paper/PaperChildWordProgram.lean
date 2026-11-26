module
public import PaperChildWordModel
public import PaperDictionarySegment

@[expose] public section

/-! Actual dictionary programs for the finite child-index surface. Traces
below are structural proof observations, not runtime logs. Encoding and
dispatch receive a fixed word charge. Dictionary internals are fully charged. -/
namespace DynamicLexBFS.PaperChildWordProgram
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperChildWordModel
open PaperAffineHash PaperLinearCursor PaperLinearDictionary PaperDictionarySegment PaperVerifierMeter

def execute {width : Nat} (seed : Seed width) (old : State) (action : Action width) : Result (State × Option Nat) :=
  let out := PaperLinearDictionary.step old.cursor seed old.table old.count action
  ⟨out.value,units out+128,0⟩

def readTrace (width bits p v : Nat) : List (Action width) := [.get (key width bits 0 p v)]

def putTrace (width bits p v : Nat) (handle : Option Nat) : List (Action width) :=
  [edit width (key width bits 0 p v) handle]

def initTrace (width bits p : Nat) : List (Action width) :=
  [.erase (key width bits 1 p 0),.put (key width bits 2 p 0) (PaperHashWords.word width 0)]

def read {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (p v : Nat) :=
  execute seed old (.get (key width bits 0 p v))

def put {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (p v : Nat) (handle : Option Nat) :=
  execute seed old (edit width (key width bits 0 p v) handle)

def initOwnerWords {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (p : Nat) : Result State :=
  let out := segment seed old (initTrace width bits p)
  ⟨out.value,units out+192,0⟩

theorem request_allowances (width bits p v : Nat) (state : CircularIndex.State Nat Nat) (handle : Option Nat) :
    (readTrace width bits p v).length≤(PaperChildIndex.readIndex state.index p v).requests ∧
    (putTrace width bits p v handle).length≤(PaperChildIndex.putIndex state.index p v handle).requests ∧
    (initTrace width bits p).length≤(PaperChildIndex.initOwner state p).requests := by
  change 1≤2 ∧ 1≤3 ∧ 2≤3
  decide

theorem read_correct {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (records : List Entry)
    (source : CircularIndex.State Nat Nat) (p v : Nat) (hm : Model seed old records)
    (hr : Rep bits (lookup records) source) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (hb : old.cursor.bits+2≤width) :
    Model seed (read bits seed old p v).value.1 records ∧
    Rep bits (lookup records) source ∧
    (read bits seed old p v).value.2=(PaperChildIndex.readIndex source.index p v).value := by
  have ht := step_correct seed old records (.get (key width bits 0 p v)) hm hb
  refine ⟨ht.1,hr,?_⟩
  change (PaperLinearDictionary.step old.cursor seed old.table old.count (.get (key width bits 0 p v))).value.2=_
  rw [ht.2.2.2]
  change lookup records (key width bits 0 p v).val=source.index p v
  rw [key_value width 2 bits 0 p v (by decide) hp hv hw]
  exact hr.index p v hp hv

theorem put_correct {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (records : List Entry)
    (source : CircularIndex.State Nat Nat) (p v : Nat) (handle : Option Nat) (hm : Model seed old records)
    (hr : Rep bits (lookup records) source) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (hvalue : ∀ value,handle=some value → value<2^width)
    (hb : old.cursor.bits+2≤width) :
    Model seed (put bits seed old p v handle).value.1 (after records (edit width (key width bits 0 p v) handle)) ∧
    Rep bits (lookup (after records (edit width (key width bits 0 p v) handle))) (indexed source p v handle) := by
  refine ⟨(step_correct seed old records (edit width (key width bits 0 p v) handle) hm hb).1,?_⟩
  have he : lookup (after records (edit width (key width bits 0 p v) handle))=
      update (lookup records) (pack bits 0 p v) handle := by
    funext query
    rw [edit_lookup records (key width bits 0 p v) handle hvalue query,
      key_value width 2 bits 0 p v (by decide) hp hv hw]
  rw [he]
  exact put_rep bits (lookup records) source p v handle hr hp hv

theorem init_lookup {width : Nat} (bits : Nat) (records : List Entry) (p : Nat)
    (hw : 2*bits+2≤width) (hp : p<2^bits) :
    lookup (PaperHashHistory.finalRecords records (initTrace width bits p))=initialized bits (lookup records) p := by
  funext query
  change lookup (putRecords (key width bits 2 p 0).val (PaperHashWords.word width 0).val
    (dropRecords (key width bits 1 p 0).val records)) query=_
  rw [lookup_put]
  have he : lookup (dropRecords (key width bits 1 p 0).val records)=
      update (lookup records) (key width bits 1 p 0).val none := by
    funext q;exact lookup_erase records (key width bits 1 p 0).val q
  rw [he,key_value width 2 bits 2 p 0 (by decide) hp (Nat.two_pow_pos bits) hw,
    key_value width 2 bits 1 p 0 (by decide) hp (Nat.two_pow_pos bits) hw,
    PaperHashWords.word_value width 0 (Nat.two_pow_pos width)]
  rfl

theorem initialize_correct {width : Nat} (bits : Nat) (seed : Seed width) (old : State) (records : List Entry)
    (source : CircularIndex.State Nat Nat) (p : Nat) (hm : Model seed old records)
    (hr : Rep bits (lookup records) source) (hw : 2*bits+2≤width) (hp : p<2^bits)
    (he : ∀ v,v<2^bits → source.index p v=none) (hroom : records.length+2<2^(width-2)) :
    Model seed (initOwnerWords bits seed old p).value (PaperHashHistory.finalRecords records (initTrace width bits p)) ∧
    Rep bits (lookup (PaperHashHistory.finalRecords records (initTrace width bits p)))
      (PaperChildIndex.initOwner source p).value := by
  have hw2 : 2≤width := by omega
  have hs := safe_margin records (initTrace width bits p) hm.words hroom
  refine ⟨PaperLinearHistory.loop_correct seed hw2 ⟨old,0,0⟩ records (initTrace width bits p) hm hs,?_⟩
  rw [init_lookup bits records p hw hp]
  exact init_rep bits (lookup records) source p hr hp he

end DynamicLexBFS.PaperChildWordProgram
