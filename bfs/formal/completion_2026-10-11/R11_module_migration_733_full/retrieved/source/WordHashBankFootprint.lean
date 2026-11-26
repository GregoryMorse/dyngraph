module
public import WordHashWordFootprint

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashBankFootprint
open WordHashLookupPacket
open WordHashWordProgram (Context Machine Expr Test Code)
open WordHashErasedWordProgram (evaluate test run)
open WordHashWordFootprint (Within interval accesses expression condition)

def ReadFree : Expr → Prop
  | .literal _ | .register _ | .metadata _ => True
  | .add l r | .subtract l r | .multiply l r => ReadFree l ∧ ReadFree r
  | .load _ => False

def GuardFree : Test → Prop
  | .equal l r | .less l r => ReadFree l ∧ ReadFree r

theorem read_free_nil {width : Nat} (context : Context width) (state : Machine width) (expr : Expr) (h : ReadFree expr) :
    expression context state expr=[] := by
  induction expr with
  | literal | register | metadata => rfl
  | add l r ihl ihr | subtract l r ihl ihr | multiply l r ihl ihr =>
    simp only [expression,ihl h.1,ihr h.2,List.nil_append]
  | load address => exact False.elim h

theorem guard_free_nil {width : Nat} (context : Context width) (state : Machine width) (guard : Test) (h : GuardFree guard) :
    condition context state guard=[] := by
  cases guard <;> simp only [condition,read_free_nil _ _ _ h.1,read_free_nil _ _ _ h.2,List.nil_append]

def Safe {width : Nat} (start cap : Nat) (initialized live : Word width) (code : Code) : Prop :=
  ∀ state,Within (interval start cap) (accesses (WordHashWordFields.environment width start cap initialized live) code state)

theorem safe_skip {width : Nat} (start cap : Nat) (initialized live : Word width) : Safe start cap initialized live .skip :=
  fun _=>WordHashWordFootprint.within_nil _

theorem safe_assign {width : Nat} (start cap : Nat) (initialized live : Word width)
    (reg : WordHashScalarLanguage.Reg) (expr : Expr) (h : ReadFree expr) : Safe start cap initialized live (.assign reg expr) := by
  intro state
  change Within _ (expression _ state expr)
  rw [read_free_nil _ _ _ h]
  exact WordHashWordFootprint.within_nil _

theorem safe_sequence {width : Nat} (start cap : Nat) (initialized live : Word width) (first second : Code)
    (hf : Safe start cap initialized live first) (hs : Safe start cap initialized live second) :
    Safe start cap initialized live (.sequence first second) := by
  intro state
  exact (WordHashWordFootprint.within_append _ _ _).mpr ⟨hf state,hs _⟩

theorem safe_branch {width : Nat} (start cap : Nat) (initialized live : Word width) (guard : Test) (yes no : Code)
    (hg : GuardFree guard) (hy : Safe start cap initialized live yes) (hn : Safe start cap initialized live no) :
    Safe start cap initialized live (.branch guard yes no) := by
  intro state
  change Within _ (condition _ state guard++_)
  rw [guard_free_nil _ _ _ hg,List.nil_append]
  split
  · exact hy state
  · exact hn state

theorem safe_field {width : Nat} (start cap : Nat) (initialized live : Word width) (store : Bool) (field : WordHashHeapFields.Field)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    Safe start cap initialized live (WordHashWordFootprint.fieldCode store field) :=
  fun state=>WordHashWordFootprint.field_access start cap initialized live state store field hf (by omega)

theorem safe_load {width : Nat} (start cap : Nat) (initialized live : Word width) (hf : start+7*cap<2^width) (hw : 7<2^width) :
    Safe start cap initialized live WordHashWordRecordLoad.loadCode :=
  fun state=>WordHashWordFootprint.record_access start cap initialized live state hf hw

theorem safe_store_at {width : Nat} (start cap : Nat) (initialized live : Word width) (index value : Expr)
    (hi : ReadFree index) (hv : ReadFree value) (hf : start+7*cap<2^width) (hw : 7<2^width) :
    Safe start cap initialized live (WordHashWordRecordAccess.storeAt index value) := by
  intro state
  let context:=WordHashWordFields.environment width start cap initialized live
  have hspan:=WordHashWordFields.span_value start cap initialized live state .data (by omega) (by omega)
  rw [←WordHashErasedWordProgram.evaluate_erasure] at hspan
  have hspanval:=word_value width (4*cap) (by omega)
  have hguard : test context state (.less index (WordHashWordFields.spanCode .data))=decide ((evaluate context state index).val<4*cap) := by
    simp only [test,context,hspan,WordHashHeapFields.span,hspanval]
  have haddrfree : ReadFree (WordHashWordRecordAccess.address index) := by
    exact ⟨⟨True.intro,True.intro,True.intro⟩,hi⟩
  change Within _ (accesses context (WordHashWordRecordAccess.storeAt index value) state)
  unfold WordHashWordRecordAccess.storeAt
  simp only [accesses,guard_free_nil _ _ _ (show GuardFree (.less index (WordHashWordFields.spanCode .data)) from ⟨hi,True.intro,True.intro⟩),List.nil_append,hguard]
  by_cases hb : (evaluate context state index).val<4*cap
  · simp only [hb,decide_true,ite_true,read_free_nil _ _ _ haddrfree,read_free_nil _ _ _ hv,List.nil_append]
    intro address hm
    simp only [List.mem_singleton] at hm
    subst address
    have ha:=WordHashWordRecordAccess.address_value start cap initialized live state index hf hw
    simp only [←WordHashErasedWordProgram.evaluate_erasure] at ha
    change interval start cap (evaluate (WordHashWordFields.environment width start cap initialized live) state (WordHashWordRecordAccess.address index))
    unfold interval
    change (evaluate (WordHashWordFields.environment width start cap initialized live) state index).val<4*cap at hb
    rw [ha,word_value width _ (by omega)]
    constructor <;> omega
  · simp only [hb,decide_false,Bool.false_eq_true,ite_false]
    exact WordHashWordFootprint.within_nil _

-- The closure rules quantify over every intermediate packet and heap. No
-- representation validity or preselected execution trace is supplied here.
theorem record_fields_safe {width : Nat} (start cap : Nat) (initialized live : Word width) (tag key value next : Expr)
    (ht : ReadFree tag) (hk : ReadFree key) (hv : ReadFree value) (hn : ReadFree next)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    Safe start cap initialized live (WordHashWordRecordStore.fields tag key value next) := by
  unfold WordHashWordRecordStore.fields
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | apply safe_sequence
    | exact safe_skip _ _ _ _
    | apply safe_store_at
    | assumption
    | constructor

theorem record_store_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordRecordStore.storeCode := by
  unfold WordHashWordRecordStore.storeCode
  apply safe_branch
  · exact ⟨True.intro,True.intro⟩
  all_goals
    apply record_fields_safe <;> first | assumption | trivial

theorem marked_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordHeads.markedCode := by
  unfold WordHashWordHeads.markedCode
  repeat' first
    | exact safe_field start cap initialized live false _ hf hw
    | apply safe_sequence
    | apply safe_branch
    | apply safe_assign
    | constructor

theorem head_read_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordHeads.readHeadCode := by
  unfold WordHashWordHeads.readHeadCode
  repeat' first
    | exact marked_safe start cap initialized live hf hw
    | exact safe_field start cap initialized live false _ hf hw
    | apply safe_sequence
    | apply safe_branch
    | apply safe_assign
    | constructor

theorem head_fresh_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordHeadWrite.freshCode := by
  unfold WordHashWordHeadWrite.freshCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact safe_field start cap initialized live true _ hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem head_write_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordHeadWrite.writeHeadCode := by
  unfold WordHashWordHeadWrite.writeHeadCode
  repeat' first
    | exact marked_safe start cap initialized live hf hw
    | exact head_fresh_safe start cap initialized live hf hw
    | exact safe_field start cap initialized live true _ hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_branch
    | apply safe_assign
    | constructor

theorem insert_append_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordInsert.appendCode := by
  unfold WordHashWordInsert.appendCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact record_store_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem insert_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordInsert.code := by
  exact safe_sequence _ _ _ _ _ _ (head_read_safe _ _ _ _ hf hw)
    (safe_sequence _ _ _ _ _ _ (insert_append_safe _ _ _ _ hf hw) (head_write_safe _ _ _ _ hf hw))

theorem overwrite_write_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordOverwrite.writeCode := by
  unfold WordHashWordOverwrite.writeCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact record_store_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem overwrite_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordOverwrite.suffixCode := by
  unfold WordHashWordOverwrite.suffixCode
  repeat' first
    | exact safe_load start cap initialized live hf hw
    | exact overwrite_write_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_branch
    | constructor

theorem unlink_clear_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordUnlinkBlocks.clearCode := by
  unfold WordHashWordUnlinkBlocks.clearCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact record_store_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem unlink_write_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordUnlinkBlocks.writeCode := by
  unfold WordHashWordUnlinkBlocks.writeCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact record_store_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem unlink_setup_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordUnlinkBound.setupCode := by
  unfold WordHashWordUnlinkBound.setupCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact head_read_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem plant_record_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordPlant.recordCode := by
  unfold WordHashWordPlant.recordCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact record_store_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem plant_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordPlant.code := by
  exact safe_sequence _ _ _ _ _ _ (head_read_safe _ _ _ _ hf hw)
    (safe_sequence _ _ _ _ _ _ (plant_record_safe _ _ _ _ hf hw) (head_write_safe _ _ _ _ hf hw))

theorem query_setup_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordQueryProgram.setupCode := by
  unfold WordHashWordQueryProgram.setupCode WordHashWordQueryProgram.initializeCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact head_read_safe start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

theorem packet_step_safe {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live WordHashWordPacketStep.code := by
  unfold WordHashWordPacketStep.code WordHashWordPacketStep.fuelCode WordHashWordPacketStep.nullCode
    WordHashWordPacketStep.compareCode WordHashWordPacketStep.valueCode WordHashWordPacketStep.nextCode
    WordHashWordPacketStep.setControl WordHashWordPacketStep.isZero
  repeat' first
    | exact safe_load start cap initialized live hf hw
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_branch
    | apply safe_assign
    | constructor

theorem put_finish_safe {width : Nat} (start cap : Nat) (initialized live : Word width) (accepted : Bool) :
    Safe start cap initialized live (WordHashWordPut.finishCode accepted) := by
  unfold WordHashWordPut.finishCode
  simp only [WordHashWordHeadWrite.block]
  repeat' first
    | exact safe_skip _ _ _ _
    | apply safe_sequence
    | apply safe_assign
    | constructor

inductive Kernel where
  | marked | headRead | headFresh | headWrite | recordLoad | recordStore
  | insert | overwrite | unlinkClear | unlinkWrite | unlinkSetup | unlinkMove
  | plant | close | querySetup | packetStep | finish (accepted : Bool)
  | field (store : Bool) (field : WordHashHeapFields.Field)
  | flag
  deriving DecidableEq

def code : Kernel → Code
  | .marked => WordHashWordHeads.markedCode
  | .headRead => WordHashWordHeads.readHeadCode
  | .headFresh => WordHashWordHeadWrite.freshCode
  | .headWrite => WordHashWordHeadWrite.writeHeadCode
  | .recordLoad => WordHashWordRecordLoad.loadCode
  | .recordStore => WordHashWordRecordStore.storeCode
  | .insert => WordHashWordInsert.code
  | .overwrite => WordHashWordOverwrite.suffixCode
  | .unlinkClear => WordHashWordUnlinkBlocks.clearCode
  | .unlinkWrite => WordHashWordUnlinkBlocks.writeCode
  | .unlinkSetup => WordHashWordUnlinkBound.setupCode
  | .unlinkMove => WordHashWordUnlinkBlocks.moveCode
  | .plant => WordHashWordPlant.code
  | .close => WordHashWordPlant.closeCode
  | .querySetup => WordHashWordQueryProgram.setupCode
  | .packetStep => WordHashWordPacketStep.code
  | .finish accepted => WordHashWordPut.finishCode accepted
  | .field store field => WordHashWordFootprint.fieldCode store field
  | .flag => .assign .answerTag (.literal 1)

theorem kernel_safe {width : Nat} (start cap : Nat) (initialized live : Word width) (kernel : Kernel)
    (hf : start+7*cap<2^width) (hw : 7<2^width) : Safe start cap initialized live (code kernel) := by
  cases kernel with
  | marked => exact marked_safe _ _ _ _ hf hw
  | headRead => exact head_read_safe _ _ _ _ hf hw
  | headFresh => exact head_fresh_safe _ _ _ _ hf hw
  | headWrite => exact head_write_safe _ _ _ _ hf hw
  | recordLoad => exact safe_load _ _ _ _ hf hw
  | recordStore => exact record_store_safe _ _ _ _ hf hw
  | insert => exact insert_safe _ _ _ _ hf hw
  | overwrite => exact overwrite_safe _ _ _ _ hf hw
  | unlinkClear => exact unlink_clear_safe _ _ _ _ hf hw
  | unlinkWrite => exact unlink_write_safe _ _ _ _ hf hw
  | unlinkSetup => exact unlink_setup_safe _ _ _ _ hf hw
  | unlinkMove => exact safe_assign _ _ _ _ _ _ True.intro
  | plant => exact plant_safe _ _ _ _ hf hw
  | close => exact safe_assign _ _ _ _ _ _ ⟨True.intro,True.intro⟩
  | querySetup => exact query_setup_safe _ _ _ _ hf hw
  | packetStep => exact packet_step_safe _ _ _ _ hf hw
  | finish accepted => exact put_finish_safe _ _ _ _ accepted
  | field store field => exact safe_field _ _ _ _ store field hf hw
  | flag => exact safe_assign _ _ _ _ _ _ True.intro

-- Fixed source templates, independent of word width, input graph and updates.
def inventory : List Kernel := [.marked,.headRead,.headFresh,.headWrite,.recordLoad,.recordStore,
  .insert,.overwrite,.unlinkClear,.unlinkWrite,.unlinkSetup,.unlinkMove,.plant,.close,.querySetup,.packetStep,
  .finish false,.finish true,.field false .values,.field false .owners,.field false .directory,.field false .data,
  .field true .values,.field true .owners,.field true .directory,.field true .data,.flag]

theorem inventory_complete (kernel : Kernel) : kernel∈inventory := by
  cases kernel <;> first
    | decide
    | (rename_i accepted;cases accepted <;> decide)
    | (rename_i store field;cases store <;> cases field <;> decide)

theorem inventory_length : inventory.length=27 := rfl

theorem kernel_physical_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width) (kernel : Kernel)
    (logical : WordHashInteriorUnlinkCost.StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity logical physical) (hw : base+capacity<2^width)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorUnlinkCost.execute (.wordCode (code kernel)) logical)
      (WordHashPhysicalStack.execute base (.wordCode (code kernel)) physical) := by
  apply WordHashWordFootprint.word_instruction_refines base capacity _ logical physical h hw
  rw [hc]
  have ha:=kernel_safe start cap initialized live kernel hf hword (WordHashInteriorStore.machine logical.store)
  intro address hm
  have hi:=ha address hm
  exact Or.inl (by unfold interval at hi;omega)
end DynamicLexBFS.WordHashBankFootprint
