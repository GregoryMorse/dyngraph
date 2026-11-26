module
public import WordHashPhysicalMutationCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalBankCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashControlFrames (live)
open WordHashInteriorStore (context)

attribute [local irreducible] WordHashPhysicalLoopCost.bankBudget
  WordHashPhysicalLoopCost.kernelProfile WordHashPhysicalLoopCost.queryProfile
  WordHashPhysicalMutationCost.callerProfile WordHashPhysicalMutationCost.putProfile
  WordHashPhysicalUnlinkCost.chainProfile WordHashInteriorBankCost.setupProfile
  WordHashInteriorBankCost.hashedProfile WordHashInteriorBankCost.queryProfile
  WordHashInteriorBankCost.putProfile WordHashInteriorBankCost.unlinkProfile
  WordHashInteriorKernelCost.queryProfile WordHashInteriorKernelCost.putStoredProfile
  WordHashInteriorKernelCost.chainProfile WordHashFlatCaller.charged WordHashFlatABI.charged
  WordHashCallerIngress.charged

def frontAllowance : Nat := 4096

def setupProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) : State width × Nat :=
  let input:=WordHashMaterializedSetup.source limit frame state.store.heap scratch fuel value next
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashFlatCaller.charged WordHashCallerIR.argumentCode incoming.1
  let staged:=WordHashFlatABI.charged (WordHashABICallSetup.program destination) loaded.1
  ({state with store:=staged.1},incoming.2+loaded.2+staged.2+16)

theorem setup_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) :
    (setupProfile limit frame destination scratch fuel value next state).1=
      WordHashPhysicalBank.setup limit frame destination scratch fuel value next state := by
  simp only [setupProfile,WordHashPhysicalBank.setup,WordHashPhysicalCaller.ingress,WordHashPhysicalCaller.raw,WordHashCompiledDispatch.caller_erasure,
    WordHashPhysicalABI.raw,WordHashCompiledDispatch.ABI_erasure,←WordHashCallerIngress.run_erasure,←WordHashFlatCaller.run_erasure,←WordHashFlatABI.run_erasure]

theorem setup_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) :
    (setupProfile limit frame destination scratch fuel value next state).2≤frontAllowance := by
  have h:=WordHashInteriorBankCost.setup_work limit frame destination state.store.heap scratch fuel value next (WordHashPhysicalStack.snapshot state)
  unfold setupProfile
  unfold WordHashInteriorBankCost.setupProfile at h
  simp only [WordHashPhysicalStack.snapshot] at h
  have he : (⟨state.store.registers,state.store.heap⟩ : WordHashFlatCaller.Store width)=state.store := rfl
  rw [he] at h
  dsimp only
  unfold frontAllowance;omega

def hashedProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) : State width × Nat :=
  let ready:=setupProfile limit frame destination scratch fuel value next state
  let out:=WordHashInteriorHash.charged (WordHashInteriorHash.program reg) ready.1.store
  ({ready.1 with store:=out.1},ready.2+out.2+6)

theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) :
    (hashedProfile limit frame destination scratch fuel value next reg state).1=
      WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg state := by
  simp only [hashedProfile,setup_erasure,←WordHashInteriorHash.run_erasure,
    WordHashPhysicalBank.hashed,WordHashPhysicalABI.hash,WordHashInteriorHash.prepare]

theorem hashed_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) :
    (hashedProfile limit frame destination scratch fuel value next reg state).2≤frontAllowance := by
  have h:=WordHashInteriorBankCost.setup_work limit frame destination state.store.heap scratch fuel value next (WordHashPhysicalStack.snapshot state)
  unfold WordHashInteriorBankCost.setupProfile at h
  simp only [WordHashPhysicalStack.snapshot] at h
  have he : (⟨state.store.registers,state.store.heap⟩ : WordHashFlatCaller.Store width)=state.store := rfl
  rw [he] at h
  unfold hashedProfile
  dsimp only
  rw [WordHashInteriorHash.program_work]
  unfold setupProfile
  dsimp only
  unfold frontAllowance;omega

def returnProfile {width : Nat} (state : State width) : State width × Nat :=
  WordHashPhysicalMutationCost.callerProfile WordHashInteriorBankCost.returnCode state

theorem return_erasure {width : Nat} (state : State width) :
    (returnProfile state).1=WordHashPhysicalBank.returned state := by
  simp only [returnProfile,WordHashPhysicalMutationCost.caller_erasure,WordHashPhysicalBank.returned]

theorem return_work {width : Nat} (state : State width) : (returnProfile state).2≤frontAllowance := by
  have h:=WordHashPhysicalMutationCost.caller_work WordHashInteriorBankCost.returnCode state
  have hb : WordHashCallerIR.bound WordHashInteriorBankCost.returnCode≤512 := by decide
  unfold returnProfile frontAllowance;omega

def refreshProfile {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) : State width × Nat :=
  let bank : WordHashHeapPut.State width:=⟨state.store.heap,headCount,liveCount⟩
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashFlatCaller.charged WordHashInteriorPorts.loadCode incoming.1
  let out:=WordHashFlatABI.charged (WordHashABIBank.refreshCode destination) loaded.1
  ({state with store:=out.1},incoming.2+loaded.2+out.2+16)

theorem refresh_erasure {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) :
    (refreshProfile frame destination headCount liveCount scratch state).1=
      WordHashPhysicalBank.refresh frame destination headCount liveCount scratch state := by
  simp only [refreshProfile,WordHashPhysicalBank.refresh,WordHashPhysicalCaller.ingress,WordHashPhysicalCaller.raw,WordHashCompiledDispatch.caller_erasure,
    WordHashPhysicalABI.raw,WordHashCompiledDispatch.ABI_erasure,←WordHashCallerIngress.run_erasure,←WordHashFlatCaller.run_erasure,←WordHashFlatABI.run_erasure]

theorem refresh_work {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) :
    (refreshProfile frame destination headCount liveCount scratch state).2≤frontAllowance := by
  let input:=WordHashInteriorPorts.source frame (⟨state.store.heap,headCount,liveCount⟩ : WordHashHeapPut.State width) scratch
  have hi:=WordHashCallerIngress.initialize_work input state.store
  have hl:=WordHashFlatCaller.work_bound WordHashInteriorPorts.loadCode (WordHashCallerIngress.charged input WordHashCallerIngress.program state.store).1
  have hb : WordHashCallerIR.bound WordHashInteriorPorts.loadCode≤512 := by decide
  have ha:=WordHashFlatABI.work_bound (WordHashABIBank.refreshCode destination)
    (WordHashFlatCaller.charged WordHashInteriorPorts.loadCode (WordHashCallerIngress.charged input WordHashCallerIngress.program state.store).1).1
  have hab : WordHashMachineABI.bound (WordHashABIBank.refreshCode destination)≤512 := by cases destination <;> decide
  unfold refreshProfile
  change (WordHashCallerIngress.charged input WordHashCallerIngress.program state.store).2+
    (WordHashFlatCaller.charged WordHashInteriorPorts.loadCode (WordHashCallerIngress.charged input WordHashCallerIngress.program state.store).1).2+
    (WordHashFlatABI.charged (WordHashABIBank.refreshCode destination)
      (WordHashFlatCaller.charged WordHashInteriorPorts.loadCode (WordHashCallerIngress.charged input WordHashCallerIngress.program state.store).1).1).2+16≤_
  unfold frontAllowance;omega

def queryProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width × Nat :=
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashPhysicalLoopCost.queryProfile base ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+6)

def putProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key value : Word width) (state : State width) : State width × Nat :=
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value state
  let entered:=WordHashPhysicalCaller.write (.argument .live) value ready.1
  let out:=WordHashPhysicalMutationCost.putProfile base entered
  let back:=returnProfile out.1
  (back.1,ready.2+3+out.2+back.2+6)

def unlinkProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width × Nat :=
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashPhysicalUnlinkCost.chainProfile base ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+6)

def plantProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (location key value : Word width) (state : State width) : State width × Nat :=
  let ready:=hashedProfile limit frame destination scratch key value location .fuel state
  let out:=WordHashPhysicalLoopCost.kernelProfile base .plant ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+6)

def closeProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) : State width × Nat :=
  let ready:=setupProfile limit frame destination scratch (live frame destination) (word width 0) (word width 0) state
  let out:=WordHashPhysicalLoopCost.kernelProfile base .close ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+6)

theorem query_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (queryProfile base limit frame destination scratch key state).1=WordHashPhysicalBank.query base limit frame destination scratch key state := by
  simp only [queryProfile,return_erasure,WordHashPhysicalLoopCost.query_erasure,hashed_erasure,WordHashPhysicalBank.query]

theorem put_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key value : Word width) (state : State width) :
    (putProfile base limit frame destination scratch key value state).1=WordHashPhysicalBank.put base limit frame destination scratch key value state := by
  simp only [putProfile,return_erasure,WordHashPhysicalMutationCost.put_erasure,hashed_erasure,WordHashPhysicalBank.put]

theorem unlink_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (unlinkProfile base limit frame destination scratch key state).1=WordHashPhysicalBank.unlink base limit frame destination scratch key state := by
  simp only [unlinkProfile,return_erasure,WordHashPhysicalUnlinkCost.chain_erasure,hashed_erasure,WordHashPhysicalBank.unlink]

theorem plant_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (location key value : Word width) (state : State width) :
    (plantProfile base limit frame destination scratch location key value state).1=
      WordHashPhysicalBank.plant base limit frame destination scratch location key value state := by
  simp only [plantProfile,return_erasure,WordHashPhysicalLoopCost.kernel_erasure,hashed_erasure,WordHashPhysicalBank.plant,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

theorem close_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) :
    (closeProfile base limit frame destination scratch state).1=WordHashPhysicalBank.close base limit frame destination scratch state := by
  simp only [closeProfile,return_erasure,WordHashPhysicalLoopCost.kernel_erasure,setup_erasure,WordHashPhysicalBank.close,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

def bankFactor : Nat := WordHashPhysicalMutationCost.queryFactor+WordHashPhysicalMutationCost.putFactor+
  WordHashPhysicalUnlinkCost.chainFactor+WordHashPhysicalLoopCost.unit+16384

theorem factor_bounds : WordHashPhysicalMutationCost.queryFactor≤bankFactor ∧
    WordHashPhysicalMutationCost.putFactor≤bankFactor ∧ WordHashPhysicalUnlinkCost.chainFactor≤bankFactor ∧
    2*frontAllowance+WordHashPhysicalLoopCost.unit+16≤bankFactor := by
  unfold bankFactor frontAllowance
  constructor
  · omega
  · constructor
    · omega
    · constructor <;> omega

theorem absorb_front (actual slope body reference : Nat) (h : actual≤slope*body+2*frontAllowance+16)
    (hs : slope≤bankFactor) (hb : body+1≤reference) : actual≤bankFactor*reference := by
  have hm:=Nat.mul_le_mul_right body hs
  have ht:=Nat.mul_le_mul_left bankFactor hb
  have hf:=factor_bounds.2.2.2
  simp only [Nat.mul_add,Nat.mul_one] at ht
  omega

theorem query_tail_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    (WordHashInteriorKernelCost.queryProfile (WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch
      (live frame destination) key (word width 0) .value state)).2+1≤
      (WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key state).2 := by
  unfold WordHashInteriorBankCost.queryProfile
  simp only [←WordHashInteriorBankCost.hashed_erasure]
  omega

theorem put_tail_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key value : Word width) (state : StackState width) :
    (WordHashInteriorKernelCost.putStoredProfile (WordHashInteriorKernelCost.replacementRaw value
      (WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state))).2+1≤
      (WordHashInteriorBankCost.putProfile limit frame destination heap scratch key value state).2 := by
  unfold WordHashInteriorBankCost.putProfile WordHashInteriorKernelCost.putValueProfile
  simp only [←WordHashInteriorBankCost.hashed_erasure,←WordHashInteriorKernelCost.replacement_erasure]
  omega

theorem unlink_tail_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    (WordHashInteriorKernelCost.chainProfile (WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch
      (live frame destination) key (word width 0) .value state)).2+1≤
      (WordHashInteriorBankCost.unlinkProfile limit frame destination heap scratch key state).2 := by
  unfold WordHashInteriorBankCost.unlinkProfile
  simp only [←WordHashInteriorBankCost.hashed_erasure]
  omega

theorem query_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (queryProfile base limit frame destination scratch key physical).2≤
      bankFactor*(WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).2 := by
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value physical
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hr : Rep base capacity lready ready.1 := by
    dsimp only [ready];rw [hashed_erasure]
    exact WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hbody:=WordHashPhysicalMutationCost.query_reference_charge base capacity _ _ _ _ lready ready.1 hr geo.fits hc hw.1 hw.2.1 (by have hh:=geo.literals;omega)
  have hfront:=hashed_work limit frame destination scratch (live frame destination) key (word width 0) .value physical
  have hback:=return_work (WordHashPhysicalLoopCost.queryProfile base ready.1).1
  apply absorb_front _ WordHashPhysicalMutationCost.queryFactor (WordHashInteriorKernelCost.queryProfile lready).2 _ _ factor_bounds.1
    (query_tail_bound limit frame destination heap scratch key logical)
  change ready.2+(WordHashPhysicalLoopCost.queryProfile base ready.1).2+(returnProfile (WordHashPhysicalLoopCost.queryProfile base ready.1).1).2+6≤_
  change ready.2≤frontAllowance at hfront
  omega

theorem put_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (putProfile base limit frame destination scratch key value physical).2≤
      bankFactor*(WordHashInteriorBankCost.putProfile limit frame destination heap scratch key value logical).2 := by
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value physical
  let entered:=WordHashPhysicalCaller.write (.argument .live) value ready.1
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  let lentered:=WordHashInteriorKernelCost.replacementRaw value lready
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hr : Rep base capacity lready ready.1 := by
    dsimp only [ready];rw [hashed_erasure]
    exact WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have he : Rep base capacity lentered entered := by
    dsimp only [lentered,entered]
    rw [WordHashPhysicalBank.replacement_full]
    exact WordHashPhysicalCaller.write_refines base capacity (.argument .live) value value lready ready.1 hr rfl
  have hctx : context lentered.store=context lready.store := by
    dsimp only [lentered]
    rw [WordHashInteriorKernelCost.replacement_store,WordHashInteriorStore.context_write_argument]
  have hbody:=WordHashPhysicalMutationCost.put_reference_charge base capacity _ _ _ _ lentered entered he geo.fits (hctx.trans hc) hw.1 hw.2.1 (by have hh:=geo.literals;omega)
  have hfront:=hashed_work limit frame destination scratch (live frame destination) key (word width 0) .value physical
  have hback:=return_work (WordHashPhysicalMutationCost.putProfile base entered).1
  apply absorb_front _ WordHashPhysicalMutationCost.putFactor (WordHashInteriorKernelCost.putStoredProfile lentered).2 _ _ factor_bounds.2.1
    (put_tail_bound limit frame destination heap scratch key value logical)
  change ready.2+3+(WordHashPhysicalMutationCost.putProfile base entered).2+(returnProfile (WordHashPhysicalMutationCost.putProfile base entered).1).2+6≤_
  change ready.2≤frontAllowance at hfront
  omega

theorem unlink_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width ((live frame destination).val+1)).val≤capacity) :
    (unlinkProfile base limit frame destination scratch key physical).2≤
      bankFactor*(WordHashInteriorBankCost.unlinkProfile limit frame destination heap scratch key logical).2 := by
  let ready:=hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value physical
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hr : Rep base capacity lready ready.1 := by
    dsimp only [ready];rw [hashed_erasure]
    exact WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hspace : lready.words.length+4+4*(word width ((live frame destination).val+1)).val≤capacity := by
    dsimp only [lready];rw [WordHashInteriorBankCost.hashed_words];exact hs
  have hbody:=WordHashPhysicalUnlinkCost.chain_reference_charge base capacity _ _ _ _ lready ready.1 hr geo.fits hc hw.1 hw.2.1 (by have hh:=geo.literals;omega) hspace
  have hfront:=hashed_work limit frame destination scratch (live frame destination) key (word width 0) .value physical
  have hback:=return_work (WordHashPhysicalUnlinkCost.chainProfile base ready.1).1
  apply absorb_front _ WordHashPhysicalUnlinkCost.chainFactor (WordHashInteriorKernelCost.chainProfile lready).2 _ _ factor_bounds.2.2.1
    (unlink_tail_bound limit frame destination heap scratch key logical)
  change ready.2+(WordHashPhysicalUnlinkCost.chainProfile base ready.1).2+(returnProfile (WordHashPhysicalUnlinkCost.chainProfile base ready.1).1).2+6≤_
  change ready.2≤frontAllowance at hfront
  omega

theorem plant_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (location key value : Word width) (state : State width) (hw : 6<2^width) :
    (plantProfile base limit frame destination scratch location key value state).2≤bankFactor := by
  let ready:=hashedProfile limit frame destination scratch key value location .fuel state
  have hf:=hashed_work limit frame destination scratch key value location .fuel state
  have hk:=Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .plant ready.1 hw) WordHashPhysicalLoopCost.kernel_allowance
  have hb:=return_work (WordHashPhysicalLoopCost.kernelProfile base .plant ready.1).1
  have he:=factor_bounds.2.2.2
  change ready.2+(WordHashPhysicalLoopCost.kernelProfile base .plant ready.1).2+(returnProfile (WordHashPhysicalLoopCost.kernelProfile base .plant ready.1).1).2+6≤_
  change ready.2≤frontAllowance at hf
  omega

theorem close_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) (hw : 6<2^width) :
    (closeProfile base limit frame destination scratch state).2≤bankFactor := by
  let ready:=setupProfile limit frame destination scratch (live frame destination) (word width 0) (word width 0) state
  have hf:=setup_work limit frame destination scratch (live frame destination) (word width 0) (word width 0) state
  have hk:=Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .close ready.1 hw) WordHashPhysicalLoopCost.kernel_allowance
  have hb:=return_work (WordHashPhysicalLoopCost.kernelProfile base .close ready.1).1
  have he:=factor_bounds.2.2.2
  change ready.2+(WordHashPhysicalLoopCost.kernelProfile base .close ready.1).2+(returnProfile (WordHashPhysicalLoopCost.kernelProfile base .close ready.1).1).2+6≤_
  change ready.2≤frontAllowance at hf
  omega

theorem query_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).1
      (queryProfile base limit frame destination scratch key physical).1 ∧
    (queryProfile base limit frame destination scratch key physical).2≤bankFactor*
      (WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.query_erasure,query_erasure]
    exact WordHashPhysicalBank.query_refines base capacity limit frame destination heap scratch key logical physical h hm geo
  · exact query_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo

theorem put_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.putProfile limit frame destination heap scratch key value logical).1
      (putProfile base limit frame destination scratch key value physical).1 ∧
    (putProfile base limit frame destination scratch key value physical).2≤bankFactor*
      (WordHashInteriorBankCost.putProfile limit frame destination heap scratch key value logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.put_erasure,put_erasure]
    exact WordHashPhysicalBank.put_refines base capacity limit frame destination heap scratch key value logical physical h hm geo
  · exact put_reference_charge base capacity limit frame destination heap scratch key value logical physical h hm geo

theorem unlink_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width ((live frame destination).val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorBankCost.unlinkProfile limit frame destination heap scratch key logical).1
      (unlinkProfile base limit frame destination scratch key physical).1 ∧
    (unlinkProfile base limit frame destination scratch key physical).2≤bankFactor*
      (WordHashInteriorBankCost.unlinkProfile limit frame destination heap scratch key logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.unlink_erasure,unlink_erasure]
    exact WordHashPhysicalBank.unlink_refines base capacity limit frame destination heap scratch key logical physical h hm geo hs
  · exact unlink_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo hs

theorem query_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (queryProfile base limit frame destination scratch key physical).2≤(bankFactor*4096)*
      (WordHashABIBank.query limit frame destination heap scratch key).work := by
  have hp:=query_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.query_work limit frame destination heap scratch key logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem put_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (putProfile base limit frame destination scratch key value physical).2≤(bankFactor*4096)*
      (WordHashABIBank.put limit frame destination heap scratch key value).work := by
  have hp:=put_reference_charge base capacity limit frame destination heap scratch key value logical physical h hm geo
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.put_work limit frame destination heap scratch key value logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem unlink_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width ((live frame destination).val+1)).val≤capacity) :
    (unlinkProfile base limit frame destination scratch key physical).2≤(bankFactor*4096)*
      (WordHashABIBank.unlink limit frame destination heap scratch key).work := by
  have hp:=unlink_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo hs
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.unlink_work limit frame destination heap scratch key logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem positive_absorb (actual reference : Nat) (ha : actual≤bankFactor) (hr : 1≤reference) :
    actual≤bankFactor*reference := by
  have h:=Nat.mul_le_mul_left bankFactor hr
  simp only [Nat.mul_one] at h
  exact Nat.le_trans ha h

theorem plant_reference_positive {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    1≤(WordHashInteriorBankCost.plantProfile limit frame destination heap scratch location key value state).2 := by
  unfold WordHashInteriorBankCost.plantProfile
  dsimp only
  omega

theorem close_reference_positive {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (state : StackState width) :
    1≤(WordHashInteriorBankCost.closeProfile limit frame destination heap scratch state).2 := by
  unfold WordHashInteriorBankCost.closeProfile
  dsimp only
  omega

theorem refresh_reference_positive {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) :
    1≤(WordHashInteriorBankCost.refreshProfile frame destination bank scratch state).2 := by
  unfold WordHashInteriorBankCost.refreshProfile
  dsimp only
  omega

theorem plant_reference_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width)
    (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (plantProfile base limit frame destination scratch location key value physical).2≤bankFactor*
      (WordHashInteriorBankCost.plantProfile limit frame destination heap scratch location key value logical).2 :=
  positive_absorb _ _ (plant_work base limit frame destination scratch location key value physical hw)
    (plant_reference_positive limit frame destination heap scratch location key value logical)

theorem close_reference_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (closeProfile base limit frame destination scratch physical).2≤bankFactor*
      (WordHashInteriorBankCost.closeProfile limit frame destination heap scratch logical).2 :=
  positive_absorb _ _ (close_work base limit frame destination scratch physical hw)
    (close_reference_positive limit frame destination heap scratch logical)

theorem refresh_reference_charge {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (logical : StackState width) (physical : State width) :
    (refreshProfile frame destination bank.headCount bank.liveCount scratch physical).2≤bankFactor*
      (WordHashInteriorBankCost.refreshProfile frame destination bank scratch logical).2 := by
  have hp:=refresh_work frame destination bank.headCount bank.liveCount scratch physical
  have hb:=factor_bounds.2.2.2
  have ha : (refreshProfile frame destination bank.headCount bank.liveCount scratch physical).2≤bankFactor := by omega
  exact positive_absorb _ _ ha (refresh_reference_positive frame destination bank scratch logical)

theorem plant_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.plantProfile limit frame destination heap scratch location key value logical).1
      (plantProfile base limit frame destination scratch location key value physical).1 ∧
    (plantProfile base limit frame destination scratch location key value physical).2≤bankFactor*
      (WordHashInteriorBankCost.plantProfile limit frame destination heap scratch location key value logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.plant_erasure,plant_erasure]
    exact WordHashPhysicalBank.plant_refines base capacity limit frame destination heap scratch location key value logical physical h hm geo
  · exact plant_reference_charge base limit frame destination heap scratch location key value logical physical (by have hh:=geo.literals;omega)

theorem close_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.closeProfile limit frame destination heap scratch logical).1
      (closeProfile base limit frame destination scratch physical).1 ∧
    (closeProfile base limit frame destination scratch physical).2≤bankFactor*
      (WordHashInteriorBankCost.closeProfile limit frame destination heap scratch logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.close_erasure,close_erasure]
    exact WordHashPhysicalBank.close_refines base capacity limit frame destination heap scratch logical physical h hm geo
  · exact close_reference_charge base limit frame destination heap scratch logical physical (by have hh:=geo.literals;omega)

theorem refresh_correct_cost {width : Nat} (base capacity : Nat) (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a) :
    Rep base capacity (WordHashInteriorBankCost.refreshProfile frame destination bank scratch logical).1
      (refreshProfile frame destination bank.headCount bank.liveCount scratch physical).1 ∧
    (refreshProfile frame destination bank.headCount bank.liveCount scratch physical).2≤bankFactor*
      (WordHashInteriorBankCost.refreshProfile frame destination bank scratch logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.refresh_erasure,refresh_erasure]
    exact WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  · exact refresh_reference_charge frame destination bank scratch logical physical

theorem plant_word_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width)
    (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (plantProfile base limit frame destination scratch location key value physical).2≤(bankFactor*4096)*
      (WordHashABIBank.plant limit frame destination heap scratch location key value).work := by
  have hp:=plant_reference_charge base limit frame destination heap scratch location key value logical physical hw
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.plant_work limit frame destination heap scratch location key value logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem close_word_charge {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (logical : StackState width) (physical : State width) (hw : 6<2^width) :
    (closeProfile base limit frame destination scratch physical).2≤(bankFactor*4096)*
      (WordHashABIBank.close limit frame destination heap scratch).work := by
  have hp:=close_reference_charge base limit frame destination heap scratch logical physical hw
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.close_work limit frame destination heap scratch logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem refresh_word_charge {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (logical : StackState width) (physical : State width) :
    (refreshProfile frame destination bank.headCount bank.liveCount scratch physical).2≤(bankFactor*4096)*
      (WordHashABIBank.refresh frame destination bank scratch).2 := by
  have hp:=refresh_reference_charge frame destination bank scratch logical physical
  have ht:=Nat.mul_le_mul_left bankFactor (WordHashInteriorBankCost.refresh_work frame destination bank scratch logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPhysicalBankCost
