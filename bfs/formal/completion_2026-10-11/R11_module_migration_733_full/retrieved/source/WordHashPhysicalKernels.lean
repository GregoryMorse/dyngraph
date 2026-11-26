module
public import WordHashPhysicalCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalKernels
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorStore (context)
open WordHashInteriorLookup (fuel)
open WordHashPhysicalLoops (kernelRaw)

def prepareQuery {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalCaller.compute (.argument .initialized) WordHashWordQueryProgram.budgetCode (kernelRaw base .querySetup state)

def query {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalLoops.lookup base (prepareQuery base state)

theorem prepare_query_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity {logical with store:=WordHashInteriorLookup.prepared logical.store} (prepareQuery base physical) := by
  have hs:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .querySetup logical physical h hw hc hb hf hword
  have hp:=WordHashPhysicalCaller.compute_refines base capacity (.argument .initialized) WordHashWordQueryProgram.budgetCode _ _ hs (by repeat' constructor)
  simpa only [prepareQuery,WordHashInteriorLookup.prepared,kernelRaw,WordHashBankFootprint.code,WordHashInteriorUnlinkCost.execute] using hp

theorem query_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.queryRaw logical) (query base physical) := by
  have hp:=prepare_query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hctx:=(WordHashInteriorLookup.prepared_context logical.store).trans hc
  exact WordHashPhysicalLoops.lookup_refines base capacity start cap initialized live _ _ hp hw hctx hb hf hword

theorem query_context {width : Nat} (logical : StackState width) : context (WordHashInteriorKernelCost.queryRaw logical).store=context logical.store :=
  (WordHashInteriorLookup.query_refinement logical.store).2.2

def overwrite {width : Nat} (base : Nat) (state : State width) : State width :=
  let searched:=query base state
  let inputs:=WordHashPhysicalStack.run base WordHashInteriorKernelCost.overwriteInputsCode searched
  kernelRaw base .overwrite inputs

theorem overwrite_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.overwriteRaw logical) (overwrite base physical) := by
  have hq:=query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hi:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorKernelCost.overwriteInputsCode _ _ hq (by repeat' constructor) hw (by exact hq.fits)
  have hctx : context (WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.overwriteInputsCode
      (WordHashInteriorKernelCost.queryRaw logical)).store=WordHashWordFields.environment width start cap initialized live := by
    rw [WordHashInteriorKernelCost.overwrite_inputs_store,WordHashInteriorKernels.overwrite_inputs_context,query_context]
    exact hc
  have ho:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .overwrite _ _ hi hw hctx hb hf hword
  simpa only [overwrite,WordHashInteriorKernelCost.overwriteRaw,kernelRaw,WordHashBankFootprint.code] using ho

theorem overwrite_context {width : Nat} (logical : StackState width) : context (WordHashInteriorKernelCost.overwriteRaw logical).store=context logical.store := by
  rw [WordHashInteriorKernelCost.overwrite_store,WordHashInteriorKernels.overwrite_context]

def prepareUnlink {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalCaller.compute (.argument .initialized) (.add (.metadata .live) (.literal 1)) (kernelRaw base .unlinkSetup state)

theorem prepare_unlink_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.prepared logical) (prepareUnlink base physical) := by
  have hs:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .unlinkSetup logical physical h hw hc hb hf hword
  have hp:=WordHashPhysicalCaller.compute_refines base capacity (.argument .initialized) (.add (.metadata .live) (.literal 1)) _ _ hs (by repeat' constructor)
  simpa only [prepareUnlink,WordHashInteriorKernelCost.prepared,kernelRaw,WordHashBankFootprint.code,WordHashInteriorUnlinkCost.execute] using hp

theorem prepared_fuel {width : Nat} (start cap : Nat) (initialized live : Word width) (logical : StackState width)
    (hc : context logical.store=WordHashWordFields.environment width start cap initialized live) (hword : 7<2^width) :
    fuel (WordHashInteriorKernelCost.prepared logical).store=word width (live.val+1) := by
  change WordHashInteriorStore.evaluate (.add (.metadata .live) (.literal 1)) (WordHashInteriorStore.run WordHashWordUnlinkBound.setupCode logical.store)=_
  rw [WordHashInteriorStore.evaluate_refinement,WordHashInteriorStore.context_run]
  simp only [WordHashErasedWordProgram.evaluate,hc,WordHashWordFields.environment,WordHashWordProgram.contextGet,word_value width 1 (by omega)]

def unlinkChain {width : Nat} (base : Nat) (state : State width) : State width :=
  let pushed:=WordHashPhysicalStack.run base WordHashInteriorKernelCost.rootPushCode state
  let ready:=prepareUnlink base pushed
  let tail:=WordHashPhysicalLoops.unlink base ready
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode tail
  let headed:=WordHashPhysicalStack.run base WordHashInteriorKernelCost.headCode popped
  kernelRaw base .headWrite headed

theorem chain_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorKernelCost.unlinkChainRaw logical) (unlinkChain base physical) := by
  let pushed:=WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.rootPushCode logical
  have hp:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorKernelCost.rootPushCode logical physical h (by repeat' constructor) hw
    (by change logical.words.length+4≤capacity;omega)
  have hctxp : context pushed.store=WordHashWordFields.environment width start cap initialized live := hc
  have hprep:=prepare_unlink_refines base capacity start cap initialized live pushed _ hp hw hctxp hb hf hword
  have hctxr : context (WordHashInteriorKernelCost.prepared pushed).store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.unlink_prepared_context pushed.store).trans hctxp
  have hspace : (WordHashInteriorKernelCost.prepared pushed).words.length+4*(fuel (WordHashInteriorKernelCost.prepared pushed).store).val≤capacity := by
    rw [WordHashInteriorKernelCost.prepared_words,prepared_fuel start cap initialized live pushed hctxp hword]
    change logical.words.length+4+4*(word width (live.val+1)).val≤capacity
    exact hs
  have hu:=WordHashPhysicalLoops.unlink_refines base capacity start cap initialized live _ _ hprep hw hctxr hb hf hword hspace
  have hctxu:=(WordHashPhysicalLoops.logical_unlink_context (WordHashInteriorKernelCost.prepared pushed)).trans hctxr
  have hpop:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.popCode _ _ hu (by repeat' constructor) hw (by exact hu.fits)
  have hh:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorKernelCost.headCode _ _ hpop (by repeat' constructor) hw (by exact hpop.fits)
  have hctxh : context (WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.headCode
      (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode
        (WordHashInteriorUnlinkCost.unlinkRaw (WordHashInteriorKernelCost.prepared pushed)))).store=
      WordHashWordFields.environment width start cap initialized live := by
    rw [WordHashInteriorKernelCost.head_store,WordHashInteriorKernels.head_inputs_context,WordHashPhysicalLoops.logical_pop_store]
    exact hctxu
  have ho:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .headWrite _ _ hh hw hctxh hb hf hword
  simpa only [unlinkChain,WordHashInteriorKernelCost.unlinkChainRaw,pushed,kernelRaw,WordHashBankFootprint.code] using ho

def put {width : Nat} (base : Nat) (state : State width) : State width :=
  let saved:=WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state
  let searched:=query base saved
  if WordHashInteriorStore.test WordHashWordPut.missing searched.store then
    if WordHashInteriorStore.test WordHashWordPut.room searched.store then
      let restored:=WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode searched
      let inputs:=WordHashPhysicalStack.run base WordHashInteriorKernelCost.putInputsCode restored
      kernelRaw base .flag (kernelRaw base .insert inputs)
    else kernelRaw base (.finish false) searched
  else
    let restored:=WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode searched
    kernelRaw base (.finish true) (overwrite base restored)

theorem put_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.putStoredRaw logical) (put base physical) := by
  let saved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode logical
  let actualSaved:=WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical
  let searched:=WordHashInteriorKernelCost.queryRaw saved
  let actualSearched:=query base actualSaved
  have hsave:=WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.saveCode logical physical h
  have hctxs : context saved.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.save_context logical.store).trans hc
  have hq : Rep base capacity searched actualSearched:=query_refines base capacity start cap initialized live saved actualSaved hsave hw hctxs hb hf hword
  have hctxq:=(query_context saved).trans hctxs
  let restored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode searched
  let actualRestored:=WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode actualSearched
  have hr : Rep base capacity restored actualRestored:=WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.restoreCode searched actualSearched hq
  have hctxr : context restored.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.restore_context searched.store).trans hctxq
  have hmissing:=WordHashPhysicalLoops.test_equal base capacity searched actualSearched hq WordHashWordPut.missing ⟨True.intro,True.intro⟩
  have hroom:=WordHashPhysicalLoops.test_equal base capacity searched actualSearched hq WordHashWordPut.room ⟨True.intro,True.intro⟩
  unfold WordHashInteriorKernelCost.putStoredRaw put
  change Rep base capacity (if WordHashInteriorStore.test WordHashWordPut.missing searched.store then _ else _)
    (if WordHashInteriorStore.test WordHashWordPut.missing actualSearched.store then _ else _)
  rw [hmissing,hroom]
  by_cases hm : WordHashInteriorStore.test WordHashWordPut.missing searched.store=true
  · dsimp only [searched,saved] at hm
    simp only [searched,saved,hm,ite_true]
    by_cases hroomyes : WordHashInteriorStore.test WordHashWordPut.room searched.store=true
    · dsimp only [searched,saved] at hroomyes
      simp only [hroomyes,ite_true]
      have hi:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorKernelCost.putInputsCode restored actualRestored hr (by repeat' constructor) hw (by exact hr.fits)
      have hctxi : context (WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.putInputsCode restored).store=
          WordHashWordFields.environment width start cap initialized live := by
        rw [WordHashInteriorKernelCost.put_inputs_store,WordHashInteriorKernels.put_inputs_context];exact hctxr
      have ha:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .insert _ _ hi hw hctxi hb hf hword
      have hctxa : context (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordInsert.code)
          (WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.putInputsCode restored)).store=
          WordHashWordFields.environment width start cap initialized live := (WordHashInteriorStore.context_run _ _).trans hctxi
      have hout:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .flag _ _ ha hw hctxa hb hf hword
      simpa only [restored,actualRestored,searched,actualSearched,saved,actualSaved,kernelRaw,WordHashBankFootprint.code] using hout
    · dsimp only [searched,saved] at hroomyes
      simp only [hroomyes,Bool.false_eq_true,ite_false]
      simpa only [searched,actualSearched,saved,actualSaved,kernelRaw,WordHashBankFootprint.code] using WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live (.finish false) searched actualSearched hq hw hctxq hb hf hword
  · dsimp only [searched,saved] at hm
    simp only [searched,saved,hm,Bool.false_eq_true,ite_false]
    have ho:=overwrite_refines base capacity start cap initialized live restored actualRestored hr hw hctxr hb hf hword
    have hctxo:=(overwrite_context restored).trans hctxr
    simpa only [restored,actualRestored,searched,actualSearched,saved,actualSaved,kernelRaw,WordHashBankFootprint.code] using WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live (.finish true) _ _ ho hw hctxo hb hf hword

theorem query_returns_sp {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) : (query base physical).sp=physical.sp := by
  have hr:=query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  apply Fin.ext
  rw [hr.height,h.height]
  rfl

theorem chain_returns_sp {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity) : (unlinkChain base physical).sp=physical.sp := by
  have hr:=chain_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  apply Fin.ext
  rw [hr.height,h.height,WordHashInteriorKernelCost.chain_words]

theorem overwrite_returns_sp {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) : (overwrite base physical).sp=physical.sp := by
  have hr:=overwrite_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  apply Fin.ext
  rw [hr.height,h.height,WordHashInteriorKernelCost.overwrite_words]

theorem put_returns_sp {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) : (put base physical).sp=physical.sp := by
  have hr:=put_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  apply Fin.ext
  rw [hr.height,h.height,WordHashInteriorKernelCost.put_stored_words]
end DynamicLexBFS.WordHashPhysicalKernels
