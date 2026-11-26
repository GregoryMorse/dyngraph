module
public import WordHashWordPut

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordUnlinkBlocks
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashWordHeadWrite (block)

def clearCode : Code := block [
  .assign .cursor (.subtract (.register .cursor) (.literal 1)),
  .assign .nodeTag (.literal 0),WordHashWordRecordStore.storeCode,
  .assign .cursor (.register .next)]

theorem clear_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) clearCode state).1.packet.cursor=state.packet.next ∧
    (run (environment width start cap initialized live) clearCode state).1.memory=
      WordHashHeapBank.writeRecord state.memory start cap (word width (state.packet.cursor.val-1)) none := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have stores:=WordHashWordRecordStore.store_refinement start cap initialized live
  simp only [clearCode,block,stores _ hf hw,run,evaluate,WordHashScalarLanguage.get,
    WordHashScalarLanguage.put,WordHashWordRecordStore.record,h0,h1,ite_true]
  exact ⟨True.intro,True.intro⟩

def writeCode : Code := block [
  .assign .answer (.register .cursor),
  .assign .cursor (.subtract (.register .cursor) (.literal 1)),
  WordHashWordRecordStore.storeCode,.assign .cursor (.register .answer)]

theorem write_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) writeCode state).1.packet.cursor=state.packet.cursor ∧
    (run (environment width start cap initialized live) writeCode state).1.memory=
      WordHashHeapBank.writeRecord state.memory start cap (word width (state.packet.cursor.val-1))
        (WordHashWordRecordStore.record state) := by
  have h1:=word_value width 1 (by omega)
  have stores:=WordHashWordRecordStore.store_refinement start cap initialized live
  simp only [writeCode,block,stores _ hf hw,run,evaluate,WordHashScalarLanguage.get,
    WordHashScalarLanguage.put,h1,WordHashWordRecordStore.record]
  exact ⟨True.intro,True.intro⟩

def moveCode : Code := .assign .cursor (.register .next)
def isNull : Test := .equal (.register .cursor) (.literal 0)
def isMissing : Test := .equal (.register .nodeTag) (.literal 0)
def isMatch : Test := .equal (.register .key) (.register .query)

-- Ten finite register writes: read/literal plus write for each (20 units).
def restore {width : Nat} (memory : Word width → Word width) (address key value next : Word width) : Machine width :=
  ⟨⟨word width 0,word width 0,address,word width 0,word width 1,key,value,next,word width 0,word width 0⟩,memory⟩

theorem block_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context clearCode state).2≤192 ∧ (run context writeCode state).2≤192 ∧
    (run context moveCode state).2=2 ∧
    (test context state isNull).2=3 ∧ (test context state isMissing).2=3 ∧ (test context state isMatch).2=3 := by
  refine ⟨Nat.le_trans (work_bound context clearCode state) (by decide),
    Nat.le_trans (work_bound context writeCode state) (by decide),rfl,rfl,rfl,rfl⟩

end DynamicLexBFS.WordHashWordUnlinkBlocks
