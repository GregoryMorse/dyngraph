module
public import WordHashPreparedEraseCallCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedEraseCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorStore (context)
open WordHashControlFrames (live)

attribute [local irreducible] WordHashPreparedPhase.kernelBudget
  WordHashPreparedLoops.queryProfile WordHashStackPhase.runProfile
  WordHashStackPhase.instructionProfile WordHashInteriorUnlinkCost.charged
  WordHashInteriorKernelCost.queryProfile WordHashPreparedEraseCallCost.foundProfile
  WordHashInteriorEraseCost.foundProfile WordHashPreparedBankEdges.hashedProfile
  WordHashInteriorBankCost.hashedProfile

def searchOverhead : Nat := 512*WordHashInteriorUnlinkCost.bound WordHashInteriorEraseCost.originalCode+4
def searchFactor : Nat := WordHashPreparedQueryCharge.queryFactor+searchOverhead
def loadFactor : Nat := WordHashPreparationShape.wordSourceOverhead WordHashInteriorErase.tailCode+64*WordHashWordProgram.bound WordHashInteriorErase.tailCode+410
def bodyFactor : Nat := searchFactor+loadFactor+WordHashPreparedEraseCallCost.foundFactor
def branchOverhead : Nat := 256+WordHashWordProgram.testWork WordHashWordErase.missing+
  WordHashWordProgram.testWork WordHashWordErase.loadMissing+WordHashWordProgram.expressionWork WordHashInteriorEraseCost.lastSlotExpr
def insideFactor : Nat := bodyFactor+branchOverhead
def eraseFactor : Nat := insideFactor+WordHashPreparedBankCost.frontAllowance+4

def searchedProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let copied:=WordHashStackPhase.runProfile base WordHashInteriorEraseCost.originalCode state
  let out:=WordHashPreparedLoops.queryProfile base copied.1
  (out.1,copied.2+out.2+4)

theorem searched_erasure {width : Nat} (base : Nat) (state : State width) :
    (searchedProfile base state).1=WordHashPhysicalErase.searched base state := by
  simp only [searchedProfile,WordHashPhysicalErase.searched,WordHashPreparedLoops.query_erasure,WordHashPhysicalStack.run_phase_erasure]

theorem searched_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized lives : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized lives)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (searchedProfile base physical).2≤searchFactor*(WordHashInteriorEraseCost.searchedProfile logical).2 := by
  let copied:=WordHashStackPhase.runProfile base WordHashInteriorEraseCost.originalCode physical
  let lcopied:=WordHashInteriorUnlinkCost.run WordHashInteriorEraseCost.originalCode logical
  have hp : Rep base capacity lcopied copied.1 := by
    dsimp only [copied];rw [WordHashPhysicalStack.run_phase_erasure]
    exact WordHashPhysicalStack.run_refines base capacity WordHashInteriorEraseCost.originalCode logical physical h (by repeat' constructor) hw
      (by simpa only [WordHashInteriorEraseCost.originalCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes,Nat.add_zero] using h.fits)
  have hbody:=WordHashPreparedQueryCharge.query_reference_charge base capacity start cap initialized lives lcopied copied.1 hp hw hc hb hf hword
  have hfront:=WordHashPhysicalStack.run_phase_work_bound base WordHashInteriorEraseCost.originalCode physical (by omega)
  have ht : (WordHashInteriorKernelCost.queryProfile lcopied).2+1≤(WordHashInteriorEraseCost.searchedProfile logical).2 := by
    unfold WordHashInteriorEraseCost.searchedProfile
    simp only [←WordHashInteriorUnlinkCost.run_erasure]
    dsimp only [lcopied];omega
  unfold searchFactor
  apply WordHashPreparedEraseCallCost.absorb WordHashPreparedQueryCharge.queryFactor searchOverhead _ _ _ (hr:=ht)
  change copied.2+(WordHashPreparedLoops.queryProfile base copied.1).2+4≤_
  change copied.2≤_ at hfront
  unfold searchOverhead;omega

def loadedProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let located:=WordHashPhysicalErase.located state
  let out:=WordHashPreparedPhase.wordProfile base WordHashInteriorErase.tailCode located
  (out.1,WordHashWordProgram.expressionWork WordHashInteriorEraseCost.locationExpr+out.2+8)

theorem loaded_erasure {width : Nat} (base : Nat) (state : State width) :
    (loadedProfile base state).1=WordHashPhysicalErase.loaded base state := by
  unfold loadedProfile WordHashPhysicalErase.loaded
  exact WordHashPreparedPhase.word_erasure base _ _

theorem loaded_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (loadedProfile base state).2≤loadFactor := by
  have hi:=WordHashPreparedPhase.word_work base WordHashInteriorErase.tailCode (WordHashPhysicalErase.located state) hw
  change WordHashWordProgram.expressionWork WordHashInteriorEraseCost.locationExpr+
    (WordHashPreparedPhase.wordProfile base WordHashInteriorErase.tailCode (WordHashPhysicalErase.located state)).2+8≤_
  have he : WordHashWordProgram.expressionWork WordHashInteriorEraseCost.locationExpr=4 := rfl
  rw [he];unfold loadFactor;omega

theorem loaded_reference_charge {width : Nat} (base : Nat) (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (loadedProfile base physical).2≤loadFactor*(WordHashInteriorEraseCost.loadedProfile logical).2 := by
  have hr : 1≤(WordHashInteriorEraseCost.loadedProfile logical).2 := by
    rw [WordHashInteriorEraseCost.loaded_work];omega
  have ht:=Nat.mul_le_mul_left loadFactor hr
  simp only [Nat.mul_one] at ht
  exact Nat.le_trans (loaded_work base physical hw) ht

def insideProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) : WordHashPhysicalErase.Outcome width × Nat :=
  let searched:=searchedProfile base state
  let common:=searched.2+WordHashWordProgram.testWork WordHashWordErase.missing+64
  if WordHashInteriorStore.test WordHashWordErase.missing searched.1.store then
    (WordHashPhysicalErase.currentOutcome searched.1,common)
  else
    let loaded:=loadedProfile base searched.1
    let tailCharge:=common+loaded.2+WordHashWordProgram.testWork WordHashWordErase.loadMissing+32
    if WordHashInteriorStore.test WordHashWordErase.loadMissing loaded.1.store then
      (WordHashPhysicalErase.currentOutcome loaded.1,tailCharge)
    else
      let out:=WordHashPreparedEraseCallCost.foundProfile (WordHashPhysicalErase.isLast loaded.1) base limit frame destination
        (context loaded.1.store).initialized (context loaded.1.store).live scratch loaded.1
      (WordHashPhysicalErase.returnedOutcome out.1,tailCharge+WordHashWordProgram.expressionWork WordHashInteriorEraseCost.lastSlotExpr+out.2+64)

theorem inside_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) :
    (insideProfile base limit frame destination scratch state).1=WordHashPhysicalErase.insideOutcome base limit frame destination scratch state := by
  simp only [insideProfile,WordHashPhysicalErase.insideOutcome,searched_erasure,loaded_erasure,WordHashPreparedEraseCallCost.found_erasure]
  split
  · rfl
  · split <;> rfl

theorem factor_bounds : searchFactor≤bodyFactor ∧ loadFactor≤bodyFactor ∧ WordHashPreparedEraseCallCost.foundFactor≤bodyFactor := by
  unfold bodyFactor;omega

theorem inside_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hc : context logical.store=WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
      (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (live frame destination))
    (hs : logical.words.length+8+4*(word width ((context logical.store).live.val+1)).val≤capacity) :
    (insideProfile base limit frame destination scratch physical).2≤insideFactor*
      (WordHashInteriorEraseCost.insideProfile limit frame destination scratch logical).2 := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hl : 7<2^width := by have hh:=geo.literals;omega
  have hq:=WordHashPhysicalErase.searched_refines base capacity _ _ _ _ logical physical h geo.fits hc hw.1 hw.2.1 hl
  have hqctx : context (WordHashInteriorEraseCost.searchedRaw logical).store=context logical.store := by
    rw [WordHashInteriorEraseCost.searched_store,WordHashInteriorErase.queried_context]
  have ht:=WordHashPhysicalErase.loaded_refines base capacity _ _ _ _ _ _ hq geo.fits (hqctx.trans hc) hw.1 hw.2.1 hl
  have qs:=Nat.le_trans (searched_reference_charge base capacity _ _ _ _ logical physical h geo.fits hc hw.1 hw.2.1 hl)
    (Nat.mul_le_mul_right (WordHashInteriorEraseCost.searchedProfile logical).2 factor_bounds.1)
  have qt:=Nat.le_trans (loaded_reference_charge base (WordHashInteriorEraseCost.searchedRaw logical) (WordHashPhysicalErase.searched base physical) (by omega))
    (Nat.mul_le_mul_right (WordHashInteriorEraseCost.loadedProfile (WordHashInteriorEraseCost.searchedRaw logical)).2 factor_bounds.2.1)
  have qf:=Nat.le_trans (WordHashPreparedEraseCallCost.found_reference_charge
    (WordHashInteriorEraseCost.isLast (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))) base capacity limit frame destination
    (WordHashInteriorEraseCost.currentBank (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))) scratch _ _ ht (by intro a _;rfl) geo
    (by simpa only [WordHashInteriorEraseCost.currentBank,WordHashInteriorEraseCost.loaded_words,WordHashInteriorEraseCost.searched_words,
      WordHashInteriorEraseCost.loaded_store,WordHashInteriorErase.tail_context,WordHashInteriorEraseCost.searched_store,WordHashInteriorErase.queried_context] using hs))
    (Nat.mul_le_mul_right _ factor_bounds.2.2)
  change (WordHashPreparedEraseCallCost.foundProfile
    (WordHashInteriorEraseCost.isLast (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))) base limit frame destination
    (context (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical)).store).initialized
    (context (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical)).store).live scratch
    (WordHashPhysicalErase.loaded base (WordHashPhysicalErase.searched base physical))).2≤_ at qf
  have hg1:=WordHashPhysicalErase.guard_equal base capacity WordHashWordErase.missing _ _ hq (by repeat' constructor)
  have hg2:=WordHashPhysicalErase.guard_equal base capacity WordHashWordErase.loadMissing _ _ ht (by repeat' constructor)
  unfold insideProfile WordHashInteriorEraseCost.insideProfile
  simp only [searched_erasure,loaded_erasure,←WordHashInteriorEraseCost.searched_erasure,←WordHashInteriorEraseCost.loaded_erasure]
  rw [hg1,hg2]
  split
  · unfold insideFactor
    apply WordHashPreparedEraseCallCost.absorb bodyFactor branchOverhead (WordHashInteriorEraseCost.searchedProfile logical).2
    · unfold branchOverhead;omega
    · unfold WordHashInteriorEraseCost.guardWork;omega
  · split
    · unfold insideFactor
      apply WordHashPreparedEraseCallCost.absorb bodyFactor branchOverhead
        ((WordHashInteriorEraseCost.searchedProfile logical).2+(WordHashInteriorEraseCost.loadedProfile (WordHashInteriorEraseCost.searchedRaw logical)).2)
      · rw [Nat.mul_add];unfold branchOverhead;omega
      · unfold WordHashInteriorEraseCost.guardWork;omega
    · rw [WordHashPhysicalErase.last_equal base capacity _ _ ht,WordHashWordFootprint.store_context_equal _ _ ht.registers]
      unfold insideFactor
      apply WordHashPreparedEraseCallCost.absorb bodyFactor branchOverhead
        ((WordHashInteriorEraseCost.searchedProfile logical).2+(WordHashInteriorEraseCost.loadedProfile (WordHashInteriorEraseCost.searchedRaw logical)).2+
          (WordHashInteriorEraseCost.foundProfile
            (WordHashInteriorEraseCost.isLast (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))) limit frame destination
            (WordHashInteriorEraseCost.currentBank (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))) scratch
            (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw logical))).2)
      · simp only [Nat.mul_add];unfold branchOverhead;omega
      · unfold WordHashInteriorEraseCost.guardWork;omega

def eraseProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : WordHashPhysicalErase.Outcome width × Nat :=
  let ready:=WordHashPreparedBankEdges.hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value state
  let out:=insideProfile base limit frame destination scratch ready.1
  (out.1,ready.2+out.2+4)

theorem erase_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (eraseProfile base limit frame destination scratch key state).1=WordHashPhysicalErase.eraseOutcome base limit frame destination scratch key state := by
  simp only [eraseProfile,WordHashPhysicalErase.eraseOutcome,inside_erasure,WordHashPreparedBankEdges.hashed_erasure]

theorem erase_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((live frame destination).val+1)).val≤capacity) :
    (eraseProfile base limit frame destination scratch key physical).2≤eraseFactor*
      (WordHashInteriorEraseCost.eraseProfile limit frame destination heap scratch key logical).2 := by
  let ready:=WordHashPreparedBankEdges.hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value physical
  let current:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  have hr : Rep base capacity current ready.1 := by
    dsimp only [ready];rw [WordHashPreparedBankEdges.hashed_erasure]
    exact WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hb:=inside_reference_charge base capacity limit frame destination scratch current ready.1 hr geo hc
    (by dsimp only [current];rw [hc,WordHashInteriorBankCost.hashed_words];exact hs)
  have hf:=WordHashPreparedBankCost.hashed_work limit frame destination scratch (live frame destination) key (word width 0) .value physical
  have ht : (WordHashInteriorEraseCost.insideProfile limit frame destination scratch current).2+1≤
      (WordHashInteriorEraseCost.eraseProfile limit frame destination heap scratch key logical).2 := by
    unfold WordHashInteriorEraseCost.eraseProfile
    simp only [←WordHashInteriorBankCost.hashed_erasure]
    dsimp only [current];omega
  have ha : (eraseProfile base limit frame destination scratch key physical).2≤
      insideFactor*(WordHashInteriorEraseCost.insideProfile limit frame destination scratch current).2+
        (WordHashPreparedBankCost.frontAllowance+4) := by
    change ready.2+(insideProfile base limit frame destination scratch ready.1).2+4≤_
    change ready.2≤WordHashPreparedBankCost.frontAllowance at hf
    omega
  have bound:=WordHashPreparedEraseCallCost.absorb _ _ _ _ _ ha ht
  simpa only [eraseFactor,Nat.add_assoc] using bound

theorem erase_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((live frame destination).val+1)).val≤capacity) :
    let expected:=WordHashInteriorEraseCost.eraseProfile limit frame destination heap scratch key logical
    let actual:=eraseProfile base limit frame destination scratch key physical
    Rep base capacity expected.1.1 actual.1.state ∧
      actual.1.heads=expected.1.2.headCount ∧ actual.1.lives=expected.1.2.liveCount ∧
      (∀ a,WordHashPhysicalStack.outside base capacity a → actual.1.state.store.heap a=expected.1.2.memory a) ∧
      actual.2≤eraseFactor*expected.2 := by
  have ho:=WordHashPhysicalErase.erase_outcome_refines base capacity limit frame destination heap scratch key logical physical h hm geo hs
  dsimp only
  refine ⟨?_,?_,?_,?_,erase_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo hs⟩
  all_goals rw [←WordHashInteriorEraseCost.erase_erasure,erase_erasure];first | exact ho.1 | exact ho.2.1 | exact ho.2.2.1 | exact ho.2.2.2

theorem erase_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((live frame destination).val+1)).val≤capacity) :
    (eraseProfile base limit frame destination scratch key physical).2≤(eraseFactor*8192)*
      (WordHashABIErase.erase limit frame destination heap scratch key).1.work := by
  have hp:=erase_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo hs
  have ht:=Nat.mul_le_mul_left eraseFactor (WordHashInteriorEraseCost.erase_work limit frame destination heap scratch key logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPreparedEraseCost
