module
public import WordHashPhysicalEraseCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalControlFrontCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalStack (State Rep)

attribute [local irreducible] WordHashPhysicalBankCost.bankFactor WordHashPhysicalEraseCost.eraseFactor
  WordHashPhysicalBankCost.refreshProfile WordHashPhysicalBankCost.putProfile
  WordHashPhysicalBankCost.setupProfile WordHashPhysicalEraseCost.eraseProfile
  WordHashStackPhase.instructionProfile WordHashInteriorBankCost.refreshProfile
  WordHashInteriorBankCost.putProfile WordHashInteriorEraseCost.eraseProfile

def cursorBudget : Nat := 512*WordHashInteriorUnlinkCost.instructionBound (.wordCode WordHashInteriorControlCost.cursorCode)
def loadBudget : Nat := 512*WordHashInteriorUnlinkCost.instructionBound (.wordCode WordHashWordRecordLoad.loadCode)
def factor : Nat := WordHashPhysicalBankCost.bankFactor+WordHashPhysicalEraseCost.eraseFactor+
  2*WordHashPhysicalBankCost.frontAllowance+cursorBudget+loadBudget+256

theorem factor_bounds : WordHashPhysicalBankCost.bankFactor+(WordHashPhysicalBankCost.frontAllowance+4)≤factor ∧
    WordHashPhysicalEraseCost.eraseFactor+(WordHashPhysicalBankCost.frontAllowance+4)≤factor ∧
    2*WordHashPhysicalBankCost.frontAllowance+cursorBudget+loadBudget+16≤factor := by
  unfold factor;omega

def putProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key value : Word width) (core : State width) : State width × Nat :=
  let current:=WordHashPhysicalBankCost.refreshProfile frame destination heads lives scratch core
  let out:=WordHashPhysicalBankCost.putProfile base limit (WordHashFlatABI.view current.1.store).frame destination scratch key value current.1
  (out.1,current.2+out.2+4)

def eraseProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (core : State width) : WordHashPhysicalErase.Outcome width × Nat :=
  let current:=WordHashPhysicalBankCost.refreshProfile frame destination heads lives scratch core
  let out:=WordHashPhysicalEraseCost.eraseProfile base limit (WordHashFlatABI.view current.1.store).frame destination scratch key current.1
  (out.1,current.2+out.2+4)

theorem put_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key value : Word width) (core : State width) :
    (putProfile base limit frame destination heads lives scratch key value core).1=
      WordHashPhysicalControl.put base limit frame destination heads lives scratch key value core := by
  simp only [putProfile,WordHashPhysicalControl.put,WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.put_erasure]

theorem erase_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (core : State width) :
    (eraseProfile base limit frame destination heads lives scratch key core).1=
      WordHashPhysicalControl.erase base limit frame destination heads lives scratch key core := by
  simp only [eraseProfile,WordHashPhysicalControl.erase,WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalEraseCost.erase_erasure]

theorem put_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (putProfile base limit frame destination bank.headCount bank.liveCount scratch key value physical).2≤factor*
      (WordHashInteriorControlCost.putProfile limit frame destination bank scratch key value logical).2 := by
  let refreshed:=WordHashPhysicalBankCost.refreshProfile frame destination bank.headCount bank.liveCount scratch physical
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical
  have hr : Rep base capacity current refreshed.1 := by
    dsimp only [refreshed];rw [WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=WordHashPhysicalErase.frame_equal base capacity current refreshed.1 hr
  have hb:=WordHashPhysicalBankCost.put_reference_charge base capacity limit (WordHashFlatABI.view current.store).frame destination
    bank.memory scratch key value current refreshed.1 hr
    (by intro a _;exact congrFun (WordHashPhysicalErase.refreshed_heap frame destination bank scratch logical) a)
    (WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch logical geo)
  have hfront:=WordHashPhysicalBankCost.refresh_work frame destination bank.headCount bank.liveCount scratch physical
  have ht : (WordHashInteriorBankCost.putProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key value current).2+1≤
      (WordHashInteriorControlCost.putProfile limit frame destination bank scratch key value logical).2 := by
    unfold WordHashInteriorControlCost.putProfile
    simp only [←WordHashInteriorBankCost.refresh_erasure]
    dsimp only [current];omega
  have ha : (putProfile base limit frame destination bank.headCount bank.liveCount scratch key value physical).2≤
      WordHashPhysicalBankCost.bankFactor*(WordHashInteriorBankCost.putProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key value current).2+
        (WordHashPhysicalBankCost.frontAllowance+4) := by
    change refreshed.2+(WordHashPhysicalBankCost.putProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch key value refreshed.1).2+4≤_
    rw [hf]
    change refreshed.2≤WordHashPhysicalBankCost.frontAllowance at hfront
    omega
  exact Nat.le_trans (WordHashPhysicalEraseCallCost.absorb _ _ _ _ _ ha ht) (Nat.mul_le_mul_right _ factor_bounds.1)

theorem erase_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    (eraseProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤factor*
      (WordHashInteriorControlCost.eraseProfile limit frame destination bank scratch key logical).2 := by
  let refreshed:=WordHashPhysicalBankCost.refreshProfile frame destination bank.headCount bank.liveCount scratch physical
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical
  have hr : Rep base capacity current refreshed.1 := by
    dsimp only [refreshed];rw [WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=WordHashPhysicalErase.frame_equal base capacity current refreshed.1 hr
  have hb:=WordHashPhysicalEraseCost.erase_reference_charge base capacity limit (WordHashFlatABI.view current.store).frame destination
    bank.memory scratch key current refreshed.1 hr
    (by intro a _;exact congrFun (WordHashPhysicalErase.refreshed_heap frame destination bank scratch logical) a)
    (WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch logical geo)
    (by simpa only [current,WordHashInteriorBankCost.refresh_words,WordHashPhysicalErase.refreshed_live] using hs)
  have hfront:=WordHashPhysicalBankCost.refresh_work frame destination bank.headCount bank.liveCount scratch physical
  have ht : (WordHashInteriorEraseCost.eraseProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key current).2+1≤
      (WordHashInteriorControlCost.eraseProfile limit frame destination bank scratch key logical).2 := by
    unfold WordHashInteriorControlCost.eraseProfile
    simp only [←WordHashInteriorBankCost.refresh_erasure]
    dsimp only [current];omega
  have ha : (eraseProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤
      WordHashPhysicalEraseCost.eraseFactor*(WordHashInteriorEraseCost.eraseProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key current).2+
        (WordHashPhysicalBankCost.frontAllowance+4) := by
    change refreshed.2+(WordHashPhysicalEraseCost.eraseProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch key refreshed.1).2+4≤_
    rw [hf]
    change refreshed.2≤WordHashPhysicalBankCost.frontAllowance at hfront
    omega
  exact Nat.le_trans (WordHashPhysicalEraseCallCost.absorb _ _ _ _ _ ha ht) (Nat.mul_le_mul_right _ factor_bounds.2.1)

def loadReadyProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) : State width × Nat :=
  let current:=WordHashPhysicalBankCost.refreshProfile frame false physical.oldHead physical.oldCount scratch physical.core
  let ready:=WordHashPhysicalBankCost.setupProfile limit (WordHashFlatABI.view current.1.store).frame false scratch physical.oldCount (word width 0) (word width 0) current.1
  let out:=WordHashStackPhase.instructionProfile base (.wordCode WordHashInteriorControlCost.cursorCode) ready.1
  (out.1,current.2+ready.2+out.2+8)

def loadProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) : State width × Nat :=
  let ready:=loadReadyProfile base limit frame scratch physical
  let out:=WordHashStackPhase.instructionProfile base (.wordCode WordHashWordRecordLoad.loadCode) ready.1
  (out.1,ready.2+out.2+4)

theorem load_ready_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) :
    (loadReadyProfile base limit frame scratch physical).1=WordHashPhysicalControl.loadReady base limit frame scratch physical := by
  simp only [loadReadyProfile,WordHashPhysicalControl.loadReady,WordHashPhysicalStack.execute,WordHashStackPhase.instruction_erasure,
    WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.setup_erasure]

theorem load_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) :
    (loadProfile base limit frame scratch physical).1=WordHashPhysicalControl.load base limit frame scratch physical := by
  simp only [loadProfile,WordHashPhysicalControl.load,WordHashPhysicalStack.execute,WordHashStackPhase.instruction_erasure,load_ready_erasure]

theorem load_ready_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) (hw : 6<2^width) :
    (loadReadyProfile base limit frame scratch physical).2≤2*WordHashPhysicalBankCost.frontAllowance+cursorBudget+8 := by
  let current:=WordHashPhysicalBankCost.refreshProfile frame false physical.oldHead physical.oldCount scratch physical.core
  let ready:=WordHashPhysicalBankCost.setupProfile limit (WordHashFlatABI.view current.1.store).frame false scratch physical.oldCount (word width 0) (word width 0) current.1
  have hr:=WordHashPhysicalBankCost.refresh_work frame false physical.oldHead physical.oldCount scratch physical.core
  have hs:=WordHashPhysicalBankCost.setup_work limit (WordHashFlatABI.view current.1.store).frame false scratch physical.oldCount (word width 0) (word width 0) current.1
  have hi:=WordHashStackPhase.instruction_work_bound base (.wordCode WordHashInteriorControlCost.cursorCode) ready.1 hw
  change current.2+ready.2+(WordHashStackPhase.instructionProfile base (.wordCode WordHashInteriorControlCost.cursorCode) ready.1).2+8≤_
  change current.2≤WordHashPhysicalBankCost.frontAllowance at hr
  change ready.2≤WordHashPhysicalBankCost.frontAllowance at hs
  unfold cursorBudget;omega

theorem load_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : WordHashPhysicalControl.State width) (hw : 6<2^width) :
    (loadProfile base limit frame scratch physical).2≤factor := by
  have hr:=load_ready_work base limit frame scratch physical hw
  have hi:=WordHashStackPhase.instruction_work_bound base (.wordCode WordHashWordRecordLoad.loadCode) (loadReadyProfile base limit frame scratch physical).1 hw
  have hb:=factor_bounds.2.2
  change (loadReadyProfile base limit frame scratch physical).2+
    (WordHashStackPhase.instructionProfile base (.wordCode WordHashWordRecordLoad.loadCode) (loadReadyProfile base limit frame scratch physical).1).2+4≤_
  change _≤loadBudget at hi
  omega

theorem load_reference_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (stack : StackState width)
    (physical : WordHashPhysicalControl.State width) (hw : 6<2^width) :
    (loadProfile base limit frame scratch physical).2≤factor*(WordHashInteriorControlCost.loadProfile limit frame data scratch stack).2 := by
  have hp : 1≤(WordHashInteriorControlCost.loadProfile limit frame data scratch stack).2 := by
    unfold WordHashInteriorControlCost.loadProfile;dsimp only;omega
  have ht:=Nat.mul_le_mul_left factor hp
  simp only [Nat.mul_one] at ht
  exact Nat.le_trans (load_work base limit frame scratch physical hw) ht

end DynamicLexBFS.WordHashPhysicalControlFrontCost
