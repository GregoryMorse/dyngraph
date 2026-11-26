module
public import WordHashPhysicalStack
public import WordHashWordRecordLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashWordFootprint
open WordHashLookupPacket
open WordHashWordProgram (Context Machine Expr Test Code contextGet)
open WordHashErasedWordProgram (evaluate test run)

-- Proof-only observers of the actual reference execution. Nested loads and
-- store destinations are included; branch and sequence inputs are actual states.
def expression {width : Nat} (context : Context width) (state : Machine width) : Expr → List (Word width)
  | .literal _ | .register _ | .metadata _ => []
  | .add l r | .subtract l r | .multiply l r => expression context state l++expression context state r
  | .load address => expression context state address++[evaluate context state address]

def condition {width : Nat} (context : Context width) (state : Machine width) : Test → List (Word width)
  | .equal l r | .less l r => expression context state l++expression context state r

def accesses {width : Nat} (context : Context width) : Code → Machine width → List (Word width)
  | .skip,_ => []
  | .assign _ expr,state => expression context state expr
  | .store address expr,state => expression context state address++expression context state expr++[evaluate context state address]
  | .sequence first second,state => accesses context first state++accesses context second (run context first state)
  | .branch guard yes no,state => condition context state guard++
      (if test context state guard then accesses context yes state else accesses context no state)

def Within {width : Nat} (allowed : Word width → Prop) (addresses : List (Word width)) : Prop :=
  ∀ address,address∈addresses → allowed address

theorem within_append {width : Nat} (allowed : Word width → Prop) (first second : List (Word width)) :
    Within allowed (first++second) ↔ Within allowed first ∧ Within allowed second := by
  constructor
  · intro h
    exact ⟨fun a ha=>h a (List.mem_append.mpr (Or.inl ha)),fun a ha=>h a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨hf,hs⟩ a ha
    rcases List.mem_append.mp ha with h|h
    · exact hf a h
    · exact hs a h

theorem within_nil {width : Nat} (allowed : Word width → Prop) : Within allowed [] := by
  intro a ha;cases ha

structure Same {width : Nat} (allowed : Word width → Prop) (left right : Machine width) : Prop where
  packet : left.packet=right.packet
  memory : ∀ address,allowed address → left.memory address=right.memory address

theorem expression_equal {width : Nat} (allowed : Word width → Prop) (context : Context width)
    (left right : Machine width) (h : Same allowed left right) (expr : Expr)
    (ha : Within allowed (expression context left expr)) : evaluate context left expr=evaluate context right expr := by
  induction expr with
  | literal | metadata => rfl
  | register reg => simp only [evaluate,h.packet]
  | add l r ihl ihr | subtract l r ihl ihr | multiply l r ihl ihr =>
    have hs:= (within_append allowed _ _).mp ha
    simp only [evaluate,ihl hs.1,ihr hs.2]
  | load pointer ih =>
    have hs:=(within_append allowed _ _).mp ha
    have hp:=ih hs.1
    change left.memory (evaluate context left pointer)=right.memory (evaluate context right pointer)
    rw [←hp]
    exact h.memory _ (hs.2 _ (by simp only [List.mem_singleton]))

theorem condition_equal {width : Nat} (allowed : Word width → Prop) (context : Context width)
    (left right : Machine width) (h : Same allowed left right) (guard : Test)
    (ha : Within allowed (condition context left guard)) : test context left guard=test context right guard := by
  cases guard <;> obtain ⟨hl,hr⟩:=(within_append allowed _ _).mp ha <;>
    simp only [test,expression_equal allowed context left right h _ hl,expression_equal allowed context left right h _ hr]

theorem run_separation {width : Nat} (allowed : Word width → Prop) (context : Context width) (code : Code)
    (left right : Machine width) (h : Same allowed left right) (ha : Within allowed (accesses context code left)) :
    Same allowed (run context code left) (run context code right) ∧
      (∀ address,¬allowed address → (run context code right).memory address=right.memory address) := by
  induction code generalizing left right with
  | skip => exact ⟨h,fun _ _=>rfl⟩
  | assign reg expr =>
    have he:=expression_equal allowed context left right h expr ha
    exact ⟨⟨by simp only [run,h.packet,he],h.memory⟩,fun _ _=>rfl⟩
  | store pointer expr =>
    have hs:=(within_append allowed _ _).mp ha
    have hs':=(within_append allowed _ _).mp hs.1
    have hp:=expression_equal allowed context left right h pointer hs'.1
    have hv:=expression_equal allowed context left right h expr hs'.2
    have hap : allowed (evaluate context left pointer):=hs.2 (evaluate context left pointer) (by simp only [List.mem_singleton])
    refine ⟨⟨h.packet,?_⟩,?_⟩
    · intro a haa
      simp only [run,WordHashHeapSlices.write,←hp,←hv]
      split
      · rfl
      · exact h.memory a haa
    · intro a hna
      have hn : a≠evaluate context left pointer := by intro he;subst a;exact hna hap
      simp only [run,WordHashHeapSlices.write,←hp,hn,ite_false]
  | sequence first second ihf ihs =>
    have hs:=(within_append allowed _ _).mp ha
    have hf:=ihf left right h hs.1
    have ht:=ihs _ _ hf.1 hs.2
    exact ⟨ht.1,fun a hn=>(ht.2 a hn).trans (hf.2 a hn)⟩
  | branch guard yes no ihy ihn =>
    have hs:=(within_append allowed _ _).mp ha
    have ht:=condition_equal allowed context left right h guard hs.1
    simp only [run,←ht]
    cases hg : test context left guard <;> simp only [hg,Bool.false_eq_true,ite_false,ite_true] at hs ⊢
    · exact ihn left right h hs.2
    · exact ihy left right h hs.2

def interval {width : Nat} (start cap : Nat) (address : Word width) : Prop :=
  start≤address.val ∧ address.val<start+7*cap

theorem cell_access {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (offset : Nat) (ho : offset<4) (hf : start+7*cap<2^width) (hw : 7<2^width)
    (hp : 0<state.packet.cursor.val) (hc : state.packet.cursor.val≤cap) :
    Within (interval start cap) (expression (WordHashWordFields.environment width start cap initialized live) state
      (WordHashWordRecordLoad.cell offset)) := by
  have hi:=WordHashWordRecordLoad.index_value (WordHashWordFields.environment width start cap initialized live) state offset ho hw
  have ha:=WordHashWordRecordAccess.address_value start cap initialized live state (WordHashWordRecordLoad.recordIndex offset) hf hw
  simp only [←WordHashErasedWordProgram.evaluate_erasure] at hi ha
  have hb:=word_value width (4*(state.packet.cursor.val-1)) (by omega)
  have hix:=word_value width (4*(state.packet.cursor.val-1)+offset) (by omega)
  have htotal:=word_value width (start+3*cap+(4*(state.packet.cursor.val-1)+offset)) (by omega)
  intro address hm
  simp only [WordHashWordRecordLoad.cell,expression,WordHashWordRecordAccess.address,
    WordHashWordRecordLoad.recordIndex,WordHashWordRecordLoad.recordBase,WordHashWordFields.offsetCode,
    List.nil_append,List.mem_singleton] at hm
  subst address
  change interval start cap (evaluate (WordHashWordFields.environment width start cap initialized live) state
    (WordHashWordRecordAccess.address (WordHashWordRecordLoad.recordIndex offset)))
  unfold interval
  rw [ha,hi,hb,hix,htotal]
  constructor <;> omega

def ValidCursor {width : Nat} (cap : Nat) (state : Machine width) : Prop :=
  0<state.packet.cursor.val ∧ state.packet.cursor.val≤cap

def Safe {width : Nat} (start cap : Nat) (context : Context width) (code : Code) : Prop :=
  ∀ state,ValidCursor cap state → Within (interval start cap) (accesses context code state) ∧ ValidCursor cap (run context code state)

theorem safe_assign {width : Nat} (start cap : Nat) (context : Context width)
    (reg : WordHashScalarLanguage.Reg) (expr : Expr) (hne : reg≠.cursor)
    (ha : ∀ state,ValidCursor cap state → Within (interval start cap) (expression context state expr)) :
    Safe start cap context (.assign reg expr) := by
  intro state hv
  refine ⟨ha state hv,?_⟩
  cases reg <;> first | exact False.elim (hne rfl) | exact hv

theorem safe_block {width : Nat} (start cap : Nat) (context : Context width) (codes : List Code)
    (hs : ∀ code,code∈codes → Safe start cap context code) : Safe start cap context (WordHashWordHeadWrite.block codes) := by
  induction codes with
  | nil => exact fun _ hv=>⟨within_nil _,hv⟩
  | cons head rest ih =>
    intro state hv
    have hh:=hs head (by simp) state hv
    have ht:=ih (fun code hc=>hs code (by simp only [List.mem_cons];exact Or.inr hc)) _ hh.2
    exact ⟨(within_append _ _ _).mpr ⟨hh.1,ht.1⟩,ht.2⟩

theorem hit_access {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hv : ValidCursor cap state) :
    Within (interval start cap) (accesses (WordHashWordFields.environment width start cap initialized live)
      WordHashWordRecordLoad.hitCode state) := by
  change Within (interval start cap) (accesses _ (WordHashWordHeadWrite.block _) state)
  refine (safe_block start cap _ _ ?_ state hv).1
  intro code hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact safe_assign start cap _ _ _ (by decide) (fun _ _=>within_nil _)
  · exact safe_assign start cap _ _ _ (by decide) (fun _ _=>within_nil _)
  · exact safe_assign start cap _ _ _ (by decide) (fun st hv=>cell_access start cap initialized live st 1 (by decide) hf hw hv.1 hv.2)
  · exact safe_assign start cap _ _ _ (by decide) (fun st hv=>cell_access start cap initialized live st 2 (by decide) hf hw hv.1 hv.2)
  · exact safe_assign start cap _ _ _ (by decide) (fun st hv=>cell_access start cap initialized live st 3 (by decide) hf hw hv.1 hv.2)

theorem missing_access {width : Nat} (context : Context width) (state : Machine width) :
    accesses context WordHashWordRecordLoad.missing state=[] := rfl

theorem record_access {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    Within (interval start cap) (accesses (WordHashWordFields.environment width start cap initialized live)
      WordHashWordRecordLoad.loadCode state) := by
  have hcap:=word_value width cap (by omega)
  have hzero:=word_value width 0 (Nat.two_pow_pos width)
  unfold WordHashWordRecordLoad.loadCode
  simp only [accesses,condition,expression,List.nil_append,WordHashWordFields.environment,
    test,evaluate,contextGet,WordHashScalarLanguage.get,hcap,hzero]
  by_cases hl : live.val<state.packet.cursor.val
  · simp only [hl,decide_true,ite_true,missing_access];exact within_nil _
  · simp only [hl,decide_false,Bool.false_eq_true,ite_false]
    by_cases hz : state.packet.cursor.val=0
    · simp only [hz,decide_true,ite_true,missing_access];exact within_nil _
    · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
      by_cases hc : cap<state.packet.cursor.val
      · simp only [hc,decide_true,ite_true,missing_access];exact within_nil _
      · simp only [hc,decide_false,Bool.false_eq_true,ite_false]
        refine (within_append _ _ _).mpr ?_
        constructor
        · simpa only [WordHashWordFields.environment,List.append_nil] using cell_access start cap initialized live state 0 (by decide) hf hw (by omega) (by omega)
        · split
          · rw [missing_access];exact within_nil _
          · exact hit_access start cap initialized live state hf hw ⟨by omega,by omega⟩
theorem store_context_equal {width : Nat} (left right : WordHashFlatCaller.Store width)
    (hr : left.registers=right.registers) : WordHashInteriorStore.context left=WordHashInteriorStore.context right :=
  congrArg (fun regs=>WordHashCallerLayout.contextView regs WordHashCallerIR.Location.context) hr

theorem store_packet_equal {width : Nat} (left right : WordHashFlatCaller.Store width)
    (hr : left.registers=right.registers) : (WordHashInteriorStore.machine left).packet=(WordHashInteriorStore.machine right).packet :=
  congrArg (fun regs=>WordHashCallerLayout.packetView regs false) hr

theorem store_run_separation {width : Nat} (allowed : Word width → Prop) (code : Code)
    (logical physical : WordHashFlatCaller.Store width) (hreg : physical.registers=logical.registers)
    (hmem : ∀ address,allowed address → physical.heap address=logical.heap address)
    (ha : Within allowed (accesses (WordHashInteriorStore.context logical) code (WordHashInteriorStore.machine logical))) :
    (WordHashInteriorStore.run code physical).registers=(WordHashInteriorStore.run code logical).registers ∧
      (∀ address,allowed address → (WordHashInteriorStore.run code physical).heap address=(WordHashInteriorStore.run code logical).heap address) ∧
      (∀ address,¬allowed address → (WordHashInteriorStore.run code physical).heap address=physical.heap address) := by
  classical
  have hctx:=store_context_equal physical logical hreg
  have hp:=store_packet_equal logical physical hreg.symm
  have hr:=run_separation allowed (WordHashInteriorStore.context logical) code
    (WordHashInteriorStore.machine logical) (WordHashInteriorStore.machine physical) ⟨hp,fun a ha=>(hmem a ha).symm⟩ ha
  have hpout : (WordHashInteriorStore.machine (WordHashInteriorStore.run code logical)).packet=
      (WordHashInteriorStore.machine (WordHashInteriorStore.run code physical)).packet := by
    rw [WordHashInteriorStore.machine_run,WordHashInteriorStore.machine_run,hctx]
    exact hr.1.packet
  have hmL:=congrArg (fun state : Machine width=>state.memory) (WordHashInteriorStore.machine_run code logical)
  have hmR:=congrArg (fun state : Machine width=>state.memory) (WordHashInteriorStore.machine_run code physical)
  change (WordHashInteriorStore.run code logical).heap=_ at hmL
  change (WordHashInteriorStore.run code physical).heap=_ at hmR
  rw [hctx] at hmR
  refine ⟨?_,?_,?_⟩
  · funext location
    by_cases hi : ∃ reg,location=WordHashCallerIR.Location.packet false reg
    · rcases hi with ⟨reg,rfl⟩
      have hv:=(congrArg (fun packet=>WordHashScalarLanguage.get packet reg) hpout).symm
      cases reg <;> exact hv
    · have hn : ∀ reg,location≠WordHashCallerIR.Location.packet false reg := by
        intro reg he;exact hi ⟨reg,he⟩
      rw [WordHashInteriorStore.other_registers code physical location hn,WordHashInteriorStore.other_registers code logical location hn]
      exact congrArg (fun regs=>regs location) hreg
  · intro address haa
    rw [hmL,hmR]
    exact (hr.1.memory address haa).symm
  · intro address hna
    rw [hmR]
    exact hr.2 address hna

theorem stack_frame {width : Nat} (base capacity : Nat) (words : List (Word width)) (old new : Word width → Word width)
    (h : WordHashPhysicalStack.StackRep base words old) (hf : words.length≤capacity) (hw : base+capacity<2^width)
    (hm : ∀ address,¬WordHashPhysicalStack.outside base capacity address → new address=old address) :
    WordHashPhysicalStack.StackRep base words new := by
  induction words with
  | nil => trivial
  | cons head rest ih =>
    have ha:=word_value width (base+rest.length) (by simp only [List.length_cons] at hf;omega)
    have hin : ¬WordHashPhysicalStack.outside base capacity (word width (base+rest.length)) := by
      simp only [WordHashPhysicalStack.outside,ha,List.length_cons] at hf ⊢
      omega
    exact ⟨(hm _ hin).trans h.1,ih h.2 (by simp only [List.length_cons] at hf;omega)⟩

theorem word_instruction_refines {width : Nat} (base capacity : Nat) (code : Code)
    (logical : WordHashInteriorUnlinkCost.StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity logical physical) (hw : base+capacity<2^width)
    (ha : Within (WordHashPhysicalStack.outside base capacity)
      (accesses (WordHashInteriorStore.context logical.store) code (WordHashInteriorStore.machine logical.store))) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorUnlinkCost.execute (.wordCode code) logical)
      (WordHashPhysicalStack.execute base (.wordCode code) physical) := by
  rw [WordHashPhysicalStack.execute_eq_direct]
  have hr:=store_run_separation (WordHashPhysicalStack.outside base capacity) code logical.store physical.store h.registers h.heap ha
  exact ⟨hr.1,h.saved,h.cursor,h.height,h.fits,stack_frame base capacity logical.words physical.store.heap
    (WordHashInteriorStore.run code physical.store).heap h.stack h.fits hw hr.2.2,hr.2.1⟩

theorem record_instruction_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : WordHashInteriorUnlinkCost.StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity logical physical) (hw : base+capacity<2^width)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordRecordLoad.loadCode) logical)
      (WordHashPhysicalStack.execute base (.wordCode WordHashWordRecordLoad.loadCode) physical) := by
  apply word_instruction_refines base capacity _ logical physical h hw
  rw [hc]
  have ha:=record_access start cap initialized live (WordHashInteriorStore.machine logical.store) hf hword
  intro address hm
  have hi:=ha address hm
  exact Or.inl (by unfold interval at hi;omega)

theorem field_address_reads {width : Nat} (context : Context width) (state : Machine width) (field : WordHashHeapFields.Field) :
    expression context state (WordHashWordFields.addressCode field)=[] := by
  cases field <;> rfl

theorem field_guard_reads {width : Nat} (context : Context width) (state : Machine width) (field : WordHashHeapFields.Field) :
    condition context state (WordHashWordFields.guardCode field)=[] := by
  cases field <;> rfl

theorem field_pointer {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : WordHashHeapFields.Field) (hf : start+7*cap<2^width) (hw : 5<2^width)
    (hi : state.packet.query.val<WordHashHeapFields.span cap field) :
    interval start cap (evaluate (WordHashWordFields.environment width start cap initialized live) state (WordHashWordFields.addressCode field)) := by
  have ha:=WordHashWordFields.address_value start cap initialized live state field hf hw hi
  rw [←WordHashErasedWordProgram.evaluate_erasure] at ha
  have hb:=WordHashHeapFields.field_end cap field
  unfold interval
  rw [ha,word_value width _ (by omega)]
  constructor <;> omega

def fieldCode (store : Bool) (field : WordHashHeapFields.Field) : Code :=
  if store then WordHashWordFields.storeCode field else WordHashWordFields.readCode field

theorem field_access {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (store : Bool) (field : WordHashHeapFields.Field) (hf : start+7*cap<2^width) (hw : 5<2^width) :
    Within (interval start cap) (accesses (WordHashWordFields.environment width start cap initialized live) (fieldCode store field) state) := by
  have hg:=WordHashWordFields.guard_value start cap initialized live state field hf hw
  rw [←WordHashErasedWordProgram.test_erasure] at hg
  cases store <;> simp only [fieldCode,Bool.false_eq_true,ite_false,ite_true,WordHashWordFields.readCode,
    WordHashWordFields.storeCode,accesses,field_guard_reads,List.nil_append,hg]
  all_goals
    by_cases hi : state.packet.query.val<WordHashHeapFields.span cap field
    · simp only [hi,decide_true,ite_true,expression,field_address_reads,List.nil_append]
      intro address hm
      simp only [List.mem_singleton] at hm
      subst address
      exact field_pointer start cap initialized live state field hf hw hi
    · simp only [hi,decide_false,Bool.false_eq_true,ite_false,expression]
      exact within_nil _

theorem field_instruction_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : WordHashInteriorUnlinkCost.StackState width) (physical : WordHashPhysicalStack.State width)
    (store : Bool) (field : WordHashHeapFields.Field)
    (h : WordHashPhysicalStack.Rep base capacity logical physical) (hw : base+capacity<2^width)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 5<2^width) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorUnlinkCost.execute (.wordCode (fieldCode store field)) logical)
      (WordHashPhysicalStack.execute base (.wordCode (fieldCode store field)) physical) := by
  apply word_instruction_refines base capacity _ logical physical h hw
  rw [hc]
  have ha:=field_access start cap initialized live (WordHashInteriorStore.machine logical.store) store field hf hword
  intro address hm
  have hi:=ha address hm
  exact Or.inl (by unfold interval at hi;omega)
end DynamicLexBFS.WordHashWordFootprint
