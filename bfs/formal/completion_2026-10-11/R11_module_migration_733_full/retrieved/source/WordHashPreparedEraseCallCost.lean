module
public import WordHashPreparedBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedEraseCallCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalErase (savedCode headCount liveCount)

attribute [local irreducible] WordHashPreparedPhase.kernelBudget
  WordHashPreparedBankEdges.refreshProfile WordHashPreparedBankCost.unlinkProfile
  WordHashPreparedBankCost.plantProfile WordHashPreparedBankCost.closeProfile
  WordHashStackPhase.runProfile WordHashInteriorUnlinkCost.charged
  WordHashInteriorBankCost.refreshProfile WordHashInteriorBankCost.unlinkProfile
  WordHashInteriorBankCost.plantProfile WordHashInteriorBankCost.closeProfile

def callbackFactor : Nat := WordHashPreparedBankCost.bankFactor+WordHashPreparedBankCost.frontAllowance+4
def protectedFactor : Nat := callbackFactor+2*WordHashPreparedLoops.unit+8
def foundFactor : Nat := protectedFactor+callbackFactor+16

theorem absorb (factor overhead part reference actual : Nat)
    (ha : actual≤factor*part+overhead) (hr : part+1≤reference) :
    actual≤(factor+overhead)*reference := by
  have ht:=Nat.mul_le_mul_left factor hr
  have h1 : 1≤reference := by omega
  have ho:=Nat.mul_le_mul_left overhead h1
  simp only [Nat.mul_add,Nat.mul_one] at ht ho
  rw [Nat.add_mul]
  omega

def unlinkProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (state : State width) : State width × Nat :=
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination heads lives scratch state
  let out:=WordHashPreparedBankCost.unlinkProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch key refreshed.1
  (out.1,refreshed.2+out.2+4)

def plantProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (location key value : Word width) (state : State width) : State width × Nat :=
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination heads lives scratch state
  let out:=WordHashPreparedBankCost.plantProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch location key value refreshed.1
  (out.1,refreshed.2+out.2+4)

def closeProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (state : State width) : State width × Nat :=
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination heads lives scratch state
  let out:=WordHashPreparedBankCost.closeProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch refreshed.1
  (out.1,refreshed.2+out.2+4)

theorem unlink_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (state : State width) :
    (unlinkProfile base limit frame destination heads lives scratch key state).1=
      WordHashPhysicalErase.unlink base limit frame destination heads lives scratch key state := by
  simp only [unlinkProfile,WordHashPhysicalErase.unlink,WordHashPreparedBankCost.unlink_erasure,WordHashPreparedBankEdges.refresh_erasure]

theorem plant_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (location key value : Word width) (state : State width) :
    (plantProfile base limit frame destination heads lives scratch location key value state).1=
      WordHashPhysicalErase.plant base limit frame destination heads lives scratch location key value state := by
  simp only [plantProfile,WordHashPhysicalErase.plant,WordHashPreparedBankCost.plant_erasure,WordHashPreparedBankEdges.refresh_erasure]

theorem close_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (state : State width) :
    (closeProfile base limit frame destination heads lives scratch state).1=
      WordHashPhysicalErase.close base limit frame destination heads lives scratch state := by
  simp only [closeProfile,WordHashPhysicalErase.close,WordHashPreparedBankCost.close_erasure,WordHashPreparedBankEdges.refresh_erasure]

theorem unlink_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    (unlinkProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤callbackFactor*
      (WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key logical).2 := by
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination bank.headCount bank.liveCount scratch physical
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical
  have hr : Rep base capacity current refreshed.1 := by
    dsimp only [refreshed];rw [WordHashPreparedBankEdges.refresh_erasure]
    exact WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=WordHashPhysicalErase.frame_equal base capacity current refreshed.1 hr
  have hb:=WordHashPreparedBankCost.unlink_reference_charge base capacity limit (WordHashFlatABI.view current.store).frame destination
    bank.memory scratch key current refreshed.1 hr
    (by intro a _;exact congrFun (WordHashPhysicalErase.refreshed_heap frame destination bank scratch logical) a)
    (WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch logical geo)
    (by simpa only [current,WordHashInteriorBankCost.refresh_words,WordHashPhysicalErase.refreshed_live] using hs)
  have hfront:=WordHashPreparedBankCost.refresh_work frame destination bank.headCount bank.liveCount scratch physical
  have htail : (WordHashInteriorBankCost.unlinkProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key current).2+1≤
      (WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key logical).2 := by
    unfold WordHashInteriorEraseCost.unlinkProfile
    simp only [←WordHashInteriorBankCost.refresh_erasure]
    dsimp only [current];omega
  have ha : (unlinkProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤
      WordHashPreparedBankCost.bankFactor*(WordHashInteriorBankCost.unlinkProfile limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key current).2+
        (WordHashPreparedBankCost.frontAllowance+4) := by
    change refreshed.2+(WordHashPreparedBankCost.unlinkProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch key refreshed.1).2+4≤_
    rw [hf]
    change refreshed.2≤WordHashPreparedBankCost.frontAllowance at hfront
    omega
  have bound:=absorb _ _ _ _ _ ha htail
  simpa only [callbackFactor,Nat.add_assoc] using bound

theorem plant_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (location key value : Word width) (physical : State width) (hw : 6<2^width) :
    (plantProfile base limit frame destination heads lives scratch location key value physical).2≤callbackFactor := by
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination heads lives scratch physical
  have hf:=WordHashPreparedBankCost.refresh_work frame destination heads lives scratch physical
  have hb:=WordHashPreparedBankCost.plant_work base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch location key value refreshed.1 hw
  change refreshed.2+(WordHashPreparedBankCost.plantProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch location key value refreshed.1).2+4≤_
  change refreshed.2≤WordHashPreparedBankCost.frontAllowance at hf
  unfold callbackFactor;omega

theorem close_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (physical : State width) (hw : 6<2^width) :
    (closeProfile base limit frame destination heads lives scratch physical).2≤callbackFactor := by
  let refreshed:=WordHashPreparedBankEdges.refreshProfile frame destination heads lives scratch physical
  have hf:=WordHashPreparedBankCost.refresh_work frame destination heads lives scratch physical
  have hb:=WordHashPreparedBankCost.close_work base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch refreshed.1 hw
  change refreshed.2+(WordHashPreparedBankCost.closeProfile base limit (WordHashFlatABI.view refreshed.1.store).frame destination scratch refreshed.1).2+4≤_
  change refreshed.2≤WordHashPreparedBankCost.frontAllowance at hf
  unfold callbackFactor;omega

theorem plant_reference_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width)
    (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (plantProfile base limit frame destination bank.headCount bank.liveCount scratch location key value physical).2≤callbackFactor*
      (WordHashInteriorEraseCost.plantProfile limit frame destination bank scratch location key value logical).2 := by
  have hp : 1≤(WordHashInteriorEraseCost.plantProfile limit frame destination bank scratch location key value logical).2 := by
    unfold WordHashInteriorEraseCost.plantProfile;dsimp only;omega
  have ht:=Nat.mul_le_mul_left callbackFactor hp
  simp only [Nat.mul_one] at ht
  exact Nat.le_trans (plant_work base limit frame destination bank.headCount bank.liveCount scratch location key value physical hw) ht

theorem close_reference_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (closeProfile base limit frame destination bank.headCount bank.liveCount scratch physical).2≤callbackFactor*
      (WordHashInteriorEraseCost.closeProfile limit frame destination bank scratch logical).2 := by
  have hp : 1≤(WordHashInteriorEraseCost.closeProfile limit frame destination bank scratch logical).2 := by
    unfold WordHashInteriorEraseCost.closeProfile;dsimp only;omega
  have ht:=Nat.mul_le_mul_left callbackFactor hp
  simp only [Nat.mul_one] at ht
  exact Nat.le_trans (close_work base limit frame destination bank.headCount bank.liveCount scratch physical hw) ht

def protectedProfile {width : Nat} (again : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (state : State width) : State width × Nat :=
  let pushed:=WordHashStackPhase.runProfile base (savedCode again) state
  let out:=unlinkProfile base limit frame destination heads lives scratch key pushed.1
  let back:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode out.1
  (back.1,pushed.2+out.2+back.2+8)

theorem protected_erasure {width : Nat} (again : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (state : State width) :
    (protectedProfile again base limit frame destination heads lives scratch key state).1=
      WordHashPhysicalErase.protectedCall again base limit frame destination heads lives scratch key state := by
  simp only [protectedProfile,WordHashPhysicalErase.protectedCall,WordHashPhysicalStack.run_phase_erasure,unlink_erasure]

theorem saved_bound (again : Bool) : WordHashInteriorUnlinkCost.bound (savedCode again)≤100 := by cases again <;> decide
theorem pop_bound : WordHashInteriorUnlinkCost.bound WordHashInteriorUnlinkCost.popCode≤100 := by decide

theorem protected_reference_charge {width : Nat} (again : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    (protectedProfile again base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤protectedFactor*
      (WordHashInteriorEraseCost.protectedProfile (savedCode again) limit frame destination bank scratch key logical).2 := by
  let pushed:=WordHashStackPhase.runProfile base (savedCode again) physical
  let lpushed:=WordHashInteriorUnlinkCost.run (savedCode again) logical
  let out:=unlinkProfile base limit frame destination bank.headCount bank.liveCount scratch key pushed.1
  have hw : 6<2^width := by have hh:=geo.literals;omega
  have hp : Rep base capacity lpushed pushed.1 := by
    dsimp only [pushed];rw [WordHashPhysicalStack.run_phase_erasure]
    exact WordHashPhysicalStack.run_refines base capacity (savedCode again) logical physical h (WordHashPhysicalErase.saved_only again) geo.fits
      (by rw [WordHashPhysicalErase.saved_pushes];omega)
  have hmp : ∀ a,WordHashPhysicalStack.outside base capacity a → lpushed.store.heap a=bank.memory a := by cases again <;> exact hm
  have hu:=unlink_reference_charge base capacity limit frame destination bank scratch key lpushed pushed.1 hp hmp geo
    (by dsimp only [lpushed];rw [WordHashPhysicalErase.saved_length];omega)
  have hsaved:=Nat.le_trans (WordHashPhysicalStack.run_phase_work_bound base (savedCode again) physical hw)
    (Nat.le_trans (Nat.mul_le_mul_left 512 (saved_bound again)) WordHashPreparedUnlinkCharge.list_allowance)
  have hpop:=Nat.le_trans (WordHashPhysicalStack.run_phase_work_bound base WordHashInteriorUnlinkCost.popCode out.1 hw)
    (Nat.le_trans (Nat.mul_le_mul_left 512 pop_bound) WordHashPreparedUnlinkCharge.list_allowance)
  have htail : (WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key lpushed).2+1≤
      (WordHashInteriorEraseCost.protectedProfile (savedCode again) limit frame destination bank scratch key logical).2 := by
    unfold WordHashInteriorEraseCost.protectedProfile
    simp only [←WordHashInteriorUnlinkCost.run_erasure]
    dsimp only [lpushed];omega
  have ha : (protectedProfile again base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤
      callbackFactor*(WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key lpushed).2+
        (2*WordHashPreparedLoops.unit+8) := by
    change pushed.2+out.2+(WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode out.1).2+8≤_
    change pushed.2≤WordHashPreparedLoops.unit at hsaved
    change out.2≤_ at hu
    omega
  have bound:=absorb _ _ _ _ _ ha htail
  simpa only [protectedFactor,Nat.add_assoc] using bound

theorem unlink_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key logical).1
      (unlinkProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).1 ∧
    (unlinkProfile base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤callbackFactor*
      (WordHashInteriorEraseCost.unlinkProfile limit frame destination bank scratch key logical).2 := by
  constructor
  · rw [←WordHashInteriorEraseCost.unlink_erasure,unlink_erasure]
    exact WordHashPhysicalErase.unlink_refines base capacity limit frame destination bank scratch key logical physical h hm geo hs
  · exact unlink_reference_charge base capacity limit frame destination bank scratch key logical physical h hm geo hs

theorem protected_correct_cost {width : Nat} (again : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.protectedProfile (savedCode again) limit frame destination bank scratch key logical).1
      (protectedProfile again base limit frame destination bank.headCount bank.liveCount scratch key physical).1 ∧
    (protectedProfile again base limit frame destination bank.headCount bank.liveCount scratch key physical).2≤protectedFactor*
      (WordHashInteriorEraseCost.protectedProfile (savedCode again) limit frame destination bank scratch key logical).2 := by
  constructor
  · rw [←WordHashInteriorEraseCost.protected_erasure,protected_erasure]
    exact WordHashPhysicalErase.protected_refines again base capacity limit frame destination bank scratch key logical physical h hm geo hs
  · exact protected_reference_charge again base capacity limit frame destination bank scratch key logical physical h hm geo hs

def foundProfile {width : Nat} (last : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (state : State width) : State width × Nat :=
  let first:=protectedProfile false base limit frame destination heads lives scratch (state.store.registers (.argument .live)) state
  if last then
    let closed:=closeProfile base limit frame destination (headCount first.1) (liveCount first.1) scratch first.1
    (closed.1,first.2+closed.2+2)
  else
    let second:=protectedProfile true base limit frame destination (headCount first.1) (liveCount first.1) scratch first.1.saved.key first.1
    let planted:=plantProfile base limit frame destination (headCount second.1) (liveCount second.1) scratch second.1.saved.address second.1.saved.key second.1.saved.value second.1
    let closed:=closeProfile base limit frame destination (headCount planted.1) (liveCount planted.1) scratch planted.1
    (closed.1,first.2+second.2+planted.2+closed.2+7)

theorem found_erasure {width : Nat} (last : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (state : State width) :
    (foundProfile last base limit frame destination heads lives scratch state).1=
      WordHashPhysicalErase.found last base limit frame destination heads lives scratch state := by
  simp only [foundProfile,WordHashPhysicalErase.found,protected_erasure,plant_erasure,close_erasure]
  split <;> rfl

theorem found_factor_bounds : protectedFactor≤foundFactor ∧ callbackFactor≤foundFactor ∧ 1≤foundFactor := by
  unfold foundFactor;omega

theorem widen_protected (actual reference : Nat) (h : actual≤protectedFactor*reference) : actual≤foundFactor*reference :=
  Nat.le_trans h (Nat.mul_le_mul_right reference found_factor_bounds.1)

theorem widen_callback (actual reference : Nat) (h : actual≤callbackFactor*reference) : actual≤foundFactor*reference :=
  Nat.le_trans h (Nat.mul_le_mul_right reference found_factor_bounds.2.1)

theorem sum_two (a b x y overhead : Nat) (ha : a≤foundFactor*x) (hb : b≤foundFactor*y) :
    a+b+overhead≤foundFactor*(x+y+overhead) := by
  have ho:=Nat.mul_le_mul_right overhead found_factor_bounds.2.2
  simp only [Nat.one_mul] at ho
  simp only [Nat.mul_add]
  omega

theorem sum_four (a b c d x y z t overhead : Nat)
    (ha : a≤foundFactor*x) (hb : b≤foundFactor*y) (hc : c≤foundFactor*z) (hd : d≤foundFactor*t) :
    a+b+c+d+overhead≤foundFactor*(x+y+z+t+overhead) := by
  have ho:=Nat.mul_le_mul_right overhead found_factor_bounds.2.2
  simp only [Nat.one_mul] at ho
  simp only [Nat.mul_add]
  omega

theorem found_reference_charge {width : Nat} (last : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    (foundProfile last base limit frame destination bank.headCount bank.liveCount scratch physical).2≤foundFactor*
      (WordHashInteriorEraseCost.foundProfile last limit frame destination bank scratch logical).2 := by
  let first:=WordHashInteriorEraseCost.protectedRaw (savedCode false) limit frame destination bank scratch (logical.store.registers (.argument .live)) logical
  let actual:=WordHashPhysicalErase.protectedCall false base limit frame destination bank.headCount bank.liveCount scratch (physical.store.registers (.argument .live)) physical
  have h1 : Rep base capacity first actual := by
    dsimp only [first,actual];rw [h.registers]
    exact WordHashPhysicalErase.protected_refines false base capacity limit frame destination bank scratch _ _ _ h hm geo hs
  have q1 : (protectedProfile false base limit frame destination bank.headCount bank.liveCount scratch (physical.store.registers (.argument .live)) physical).2≤foundFactor*
      (WordHashInteriorEraseCost.protectedProfile (savedCode false) limit frame destination bank scratch (logical.store.registers (.argument .live)) logical).2 := by
    apply widen_protected
    rw [h.registers]
    exact protected_reference_charge false base capacity limit frame destination bank scratch _ _ _ h hm geo hs
  have hc1:=WordHashPhysicalErase.result_counters base capacity first actual h1
  have hl1 : (WordHashInteriorEraseCost.result first).liveCount=bank.liveCount :=
    WordHashPhysicalErase.protected_live false base capacity limit frame destination bank scratch _ logical geo
  have hw1 : first.words=logical.words :=
    (WordHashInteriorEraseCost.protected_output (savedCode false) limit frame destination bank scratch _ logical (WordHashInteriorEraseCost.payload logical)
      (congrArg StackState.words (WordHashInteriorEraseCost.save_output logical))).2.1
  have hspace : first.words.length+8+4*(word width ((WordHashInteriorEraseCost.result first).liveCount.val+1)).val≤capacity := by
    rw [hl1,hw1];exact hs
  have hwide : 6<2^width := by have hh:=geo.literals;omega
  unfold foundProfile WordHashInteriorEraseCost.foundProfile
  simp only [protected_erasure,plant_erasure,←WordHashInteriorEraseCost.protected_erasure,←WordHashInteriorEraseCost.plant_erasure]
  cases last
  · change _≤foundFactor*(_+_+_+_+7)
    rw [hc1.1,hc1.2,h1.saved]
    let second:=WordHashInteriorEraseCost.protectedRaw (savedCode true) limit frame destination (WordHashInteriorEraseCost.result first) scratch first.saved.key first
    let actual2:=WordHashPhysicalErase.protectedCall true base limit frame destination (WordHashInteriorEraseCost.result first).headCount (WordHashInteriorEraseCost.result first).liveCount scratch first.saved.key actual
    have h2 : Rep base capacity second actual2 := WordHashPhysicalErase.protected_refines true base capacity limit frame destination
      (WordHashInteriorEraseCost.result first) scratch first.saved.key first actual h1 (by intro a _;rfl) geo hspace
    have q2:=widen_protected _ _ (protected_reference_charge true base capacity limit frame destination
      (WordHashInteriorEraseCost.result first) scratch first.saved.key first actual h1 (by intro a _;rfl) geo hspace)
    have hc2:=WordHashPhysicalErase.result_counters base capacity second actual2 h2
    rw [hc2.1,hc2.2,h2.saved]
    have hp:=WordHashPhysicalErase.plant_refines base capacity limit frame destination (WordHashInteriorEraseCost.result second)
      scratch second.saved.address second.saved.key second.saved.value second actual2 h2 (by intro a _;rfl) geo
    have qp:=widen_callback _ _ (plant_reference_charge base limit frame destination (WordHashInteriorEraseCost.result second)
      scratch second.saved.address second.saved.key second.saved.value second actual2 hwide)
    have hcp:=WordHashPhysicalErase.result_counters base capacity _ _ hp
    rw [hcp.1,hcp.2]
    let planted:=WordHashInteriorEraseCost.plantRaw limit frame destination (WordHashInteriorEraseCost.result second)
      scratch second.saved.address second.saved.key second.saved.value second
    let actualP:=WordHashPhysicalErase.plant base limit frame destination (WordHashInteriorEraseCost.result second).headCount
      (WordHashInteriorEraseCost.result second).liveCount scratch second.saved.address second.saved.key second.saved.value actual2
    have qc:=widen_callback _ _ (close_reference_charge base limit frame destination (WordHashInteriorEraseCost.result planted) scratch planted actualP hwide)
    exact sum_four _ _ _ _ _ _ _ _ 7 q1 q2 qp qc
  · rw [hc1.1,hc1.2]
    have qc:=widen_callback _ _ (close_reference_charge base limit frame destination (WordHashInteriorEraseCost.result first) scratch first actual hwide)
    exact sum_two _ _ _ _ 2 q1 qc

theorem found_correct_cost {width : Nat} (last : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.foundProfile last limit frame destination bank scratch logical).1
      (foundProfile last base limit frame destination bank.headCount bank.liveCount scratch physical).1 ∧
    (foundProfile last base limit frame destination bank.headCount bank.liveCount scratch physical).2≤foundFactor*
      (WordHashInteriorEraseCost.foundProfile last limit frame destination bank scratch logical).2 := by
  constructor
  · rw [←WordHashInteriorEraseCost.found_erasure,found_erasure]
    exact WordHashPhysicalErase.found_refines last base capacity limit frame destination bank scratch logical physical h hm geo hs
  · exact found_reference_charge last base capacity limit frame destination bank scratch logical physical h hm geo hs

end DynamicLexBFS.WordHashPreparedEraseCallCost
