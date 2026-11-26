module
public import WordHashPhysicalABI

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalBank
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorStore (context)
open WordHashControlFrames (live)

def setup {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) : State width :=
  let input:=WordHashMaterializedSetup.source limit frame state.store.heap scratch fuel value next
  let incoming:=WordHashPhysicalCaller.ingress input WordHashCallerIngress.program state
  let loaded:=WordHashPhysicalCaller.raw WordHashCallerIR.argumentCode incoming
  WordHashPhysicalABI.raw (WordHashABICallSetup.program destination) loaded

theorem setup_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a) :
    Rep base capacity (WordHashInteriorBankCost.setupRaw limit frame destination heap scratch fuel value next logical)
      (setup limit frame destination scratch fuel value next physical) := by
  let input:=WordHashMaterializedSetup.source limit frame heap scratch fuel value next
  let incoming : StackState width:=⟨WordHashCallerIngress.run input WordHashCallerIngress.program ⟨logical.store.registers,heap⟩,logical.words,logical.saved,logical.cursor⟩
  let actual:=WordHashPhysicalCaller.ingress {input with heap:=physical.store.heap} WordHashCallerIngress.program physical
  have hi : Rep base capacity incoming actual := by
    dsimp only [actual]
    rw [WordHashPhysicalCaller.ingress_source_heap_unused]
    exact WordHashPhysicalCaller.initialize_refines base capacity input logical physical h hm
  have ha:=WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.argumentCode incoming actual hi
  have hs:=WordHashPhysicalABI.raw_refines base capacity (WordHashABICallSetup.program destination) _ _ ha (WordHashPhysicalABI.setup_pure destination)
  simpa only [setup,WordHashInteriorBankCost.setupRaw,incoming,actual,input,WordHashPhysicalCaller.raw,WordHashCompiledDispatch.caller_erasure,
    WordHashPhysicalABI.raw,WordHashCompiledDispatch.ABI_erasure,WordHashMaterializedSetup.source,WordHashInteriorKernelCost.callerRaw] using hs

def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) : State width :=
  WordHashPhysicalABI.hash reg (setup limit frame destination scratch fuel value next state)

theorem hashed_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a) :
    Rep base capacity (WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch fuel value next reg logical)
      (hashed limit frame destination scratch fuel value next reg physical) := by
  have hs:=setup_refines base capacity limit frame destination heap scratch fuel value next logical physical h hm
  exact WordHashPhysicalABI.hash_refines base capacity reg _ _ hs

def returned {width : Nat} (state : State width) : State width := WordHashPhysicalCaller.raw WordHashInteriorBankCost.returnCode state

theorem return_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) : Rep base capacity (WordHashInteriorBankCost.returnRaw logical) (returned physical) :=
  WordHashPhysicalCaller.raw_refines base capacity WordHashInteriorBankCost.returnCode logical physical h

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) : State width :=
  let bank : WordHashHeapPut.State width:=⟨state.store.heap,headCount,liveCount⟩
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming:=WordHashPhysicalCaller.ingress input WordHashCallerIngress.program state
  let loaded:=WordHashPhysicalCaller.raw WordHashInteriorPorts.loadCode incoming
  WordHashPhysicalABI.raw (WordHashABIBank.refreshCode destination) loaded

theorem refresh_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a) :
    Rep base capacity (WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical)
      (refresh frame destination bank.headCount bank.liveCount scratch physical) := by
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming : StackState width:=⟨WordHashCallerIngress.run input WordHashCallerIngress.program ⟨logical.store.registers,bank.memory⟩,logical.words,logical.saved,logical.cursor⟩
  let actual:=WordHashPhysicalCaller.ingress {input with heap:=physical.store.heap} WordHashCallerIngress.program physical
  have hi : Rep base capacity incoming actual := by
    dsimp only [actual]
    rw [WordHashPhysicalCaller.ingress_source_heap_unused]
    exact WordHashPhysicalCaller.initialize_refines base capacity input logical physical h hm
  have ha:=WordHashPhysicalCaller.raw_refines base capacity WordHashInteriorPorts.loadCode incoming actual hi
  have hs:=WordHashPhysicalABI.raw_refines base capacity (WordHashABIBank.refreshCode destination) _ _ ha (WordHashPhysicalABI.refresh_pure destination)
  simpa only [refresh,WordHashInteriorBankCost.refreshRaw,incoming,actual,input,WordHashPhysicalCaller.raw,WordHashCompiledDispatch.caller_erasure,
    WordHashPhysicalABI.raw,WordHashCompiledDispatch.ABI_erasure,WordHashInteriorPorts.source,WordHashMaterializedSetup.source,WordHashInteriorKernelCost.callerRaw] using hs

theorem setup_context {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (logical : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    context (WordHashInteriorBankCost.setupRaw limit frame destination heap scratch fuel value next logical).store=
      WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
        (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (live frame destination) := by
  rw [WordHashInteriorBankCost.setup_store]
  change (WordHashMaterializedSetup.assemble limit frame destination heap scratch fuel value next).context=_
  rw [(WordHashMaterializedSetup.assemble_erasure limit frame destination heap scratch fuel value next).1,
    (WordHashABICallSetup.assemble_refinement limit frame destination heap scratch fuel value next hw hb).1,
    WordHashABIBank.context_environment]

theorem hashed_context {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (logical : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    context (WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch fuel value next reg logical).store=
      WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
        (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (live frame destination) := by
  rw [WordHashInteriorBankCost.hashedRaw,WordHashInteriorHash.context_prepare]
  exact setup_context limit frame destination heap scratch fuel value next logical hw hb

-- Geometry of the actual incoming frame, not a ready bank/context contract.
-- Whole-controller allocation and representation invariants must instantiate it.
structure Layout {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool) : Prop where
  fits : base+capacity<2^width
  pastBanks : 1+14*limit.val≤base
  selected : (WordHashControlFrames.capacity frame destination).val≤limit.val
  literals : 14<2^width

theorem layout_window {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (h : Layout base capacity limit frame destination) :
    WordHashABIBank.start limit frame destination+7*(WordHashControlFrames.capacity frame destination).val≤base ∧
      WordHashABIBank.start limit frame destination+7*(WordHashControlFrames.capacity frame destination).val<2^width ∧
      1+7*limit.val<2^width := by
  have hs:=h.selected
  have hb:=h.pastBanks
  have hw:=h.fits
  unfold WordHashABIBank.start
  cases WordHashFlatControl.unflag (WordHashControlFrames.slot frame destination) <;> simp only [WordHashArena.base,Bool.false_eq_true,ite_false,ite_true] <;> constructor
  all_goals first | omega | (constructor <;> omega)
def query {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width :=
  returned (WordHashPhysicalKernels.query base (hashed limit frame destination scratch (live frame destination) key (word width 0) .value state))

def put {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key value : Word width) (state : State width) : State width :=
  let ready:=hashed limit frame destination scratch (live frame destination) key (word width 0) .value state
  returned (WordHashPhysicalKernels.put base (WordHashPhysicalCaller.write (.argument .live) value ready))

def unlink {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width :=
  returned (WordHashPhysicalKernels.unlinkChain base (hashed limit frame destination scratch (live frame destination) key (word width 0) .value state))

def plant {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (location key value : Word width) (state : State width) : State width :=
  returned (WordHashPhysicalLoops.kernelRaw base .plant (hashed limit frame destination scratch key value location .fuel state))

def close {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) : State width :=
  returned (WordHashPhysicalLoops.kernelRaw base .close (setup limit frame destination scratch (live frame destination) (word width 0) (word width 0) state))

theorem query_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.queryRaw limit frame destination heap scratch key logical)
      (query base limit frame destination scratch key physical) := by
  have hw:=layout_window base capacity limit frame destination geo
  have hr:=hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hq:=WordHashPhysicalKernels.query_refines base capacity _ _ _ _ _ _ hr geo.fits hc hw.1 hw.2.1 (by have h:=geo.literals;omega)
  exact return_refines base capacity _ _ hq

theorem replacement_full {width : Nat} (value : Word width) (logical : StackState width) :
    WordHashInteriorKernelCost.replacementRaw value logical={logical with store:=WordHashFlatCaller.write logical.store (.argument .live) value} := rfl

theorem put_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.putRaw limit frame destination heap scratch key value logical)
      (put base limit frame destination scratch key value physical) := by
  have hw:=layout_window base capacity limit frame destination geo
  let ready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  have hr:=hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc : context ready.store=WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
      (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (live frame destination) :=
    hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hi:=WordHashPhysicalCaller.write_refines base capacity (.argument .live) value value ready _ hr rfl
  rw [←replacement_full value ready] at hi
  have hctx : context (WordHashInteriorKernelCost.replacementRaw value ready).store=context ready.store := by
    rw [WordHashInteriorKernelCost.replacement_store,WordHashInteriorStore.context_write_argument]
  have hp:=WordHashPhysicalKernels.put_refines base capacity _ _ _ _ _ _ hi geo.fits (hctx.trans hc) hw.1 hw.2.1 (by have h:=geo.literals;omega)
  exact return_refines base capacity _ _ hp

theorem unlink_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width ((live frame destination).val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorBankCost.unlinkRaw limit frame destination heap scratch key logical)
      (unlink base limit frame destination scratch key physical) := by
  have hw:=layout_window base capacity limit frame destination geo
  have hr:=hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hu:=WordHashPhysicalKernels.chain_refines base capacity _ _ _ _ _ _ hr geo.fits hc hw.1 hw.2.1
    (by have h:=geo.literals;omega) (by simpa only [WordHashInteriorBankCost.hashed_words] using hs)
  exact return_refines base capacity _ _ hu

theorem plant_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.plantRaw limit frame destination heap scratch location key value logical)
      (plant base limit frame destination scratch location key value physical) := by
  have hw:=layout_window base capacity limit frame destination geo
  have hr:=hashed_refines base capacity limit frame destination heap scratch key value location .fuel logical physical h hm
  have hc:=hashed_context limit frame destination heap scratch key value location .fuel logical geo.literals hw.2.2
  have hp:=WordHashBankFootprint.kernel_physical_refines base capacity _ _ _ _ .plant _ _ hr geo.fits hc hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have ho:=return_refines base capacity _ _ hp
  simpa only [plant,WordHashInteriorBankCost.plantRaw,WordHashPhysicalLoops.kernelRaw,WordHashBankFootprint.code] using ho

theorem close_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.closeRaw limit frame destination heap scratch logical)
      (close base limit frame destination scratch physical) := by
  have hw:=layout_window base capacity limit frame destination geo
  have hr:=setup_refines base capacity limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) logical physical h hm
  have hc:=setup_context limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) logical geo.literals hw.2.2
  have hp:=WordHashBankFootprint.kernel_physical_refines base capacity _ _ _ _ .close _ _ hr geo.fits hc hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have ho:=return_refines base capacity _ _ hp
  simpa only [close,WordHashInteriorBankCost.closeRaw,WordHashPhysicalLoops.kernelRaw,WordHashBankFootprint.code] using ho

theorem setup_retains_ram {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (physical : State width) :
    (setup limit frame destination scratch fuel value next physical).store.heap=physical.store.heap := by
  unfold setup WordHashPhysicalABI.raw WordHashPhysicalCaller.raw WordHashPhysicalCaller.ingress
  simp only [WordHashCompiledDispatch.ABI_erasure,WordHashCompiledDispatch.caller_erasure]
  rw [WordHashPhysicalABI.run_heap _ _ (WordHashPhysicalABI.setup_pure destination),
    WordHashPhysicalCaller.run_heap,WordHashCallerIngress.heap_output]

theorem hashed_retains_ram {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (physical : State width) :
    (hashed limit frame destination scratch fuel value next reg physical).store.heap=physical.store.heap := by
  unfold hashed WordHashPhysicalABI.hash
  rw [WordHashInteriorHash.heap_prepare,setup_retains_ram]

theorem refresh_retains_ram {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (physical : State width) :
    (refresh frame destination headCount liveCount scratch physical).store.heap=physical.store.heap := by
  unfold refresh WordHashPhysicalABI.raw WordHashPhysicalCaller.raw WordHashPhysicalCaller.ingress
  simp only [WordHashCompiledDispatch.ABI_erasure,WordHashCompiledDispatch.caller_erasure]
  rw [WordHashPhysicalABI.run_heap _ _ (WordHashPhysicalABI.refresh_pure destination),
    WordHashPhysicalCaller.run_heap,WordHashCallerIngress.heap_output]
end DynamicLexBFS.WordHashPhysicalBank
