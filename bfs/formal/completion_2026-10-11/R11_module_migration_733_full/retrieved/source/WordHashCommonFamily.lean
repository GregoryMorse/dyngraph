module
public import WordHashCommonSource
public import WordHashPreparedHistoryCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonFamily
open WordHashCommonSource (Source)
open WordHashCommonRAM (Memory Typed Rep)

inductive Caller where
  | argument | bankReturn | portsLoad | save | restore | returnOutput | commit | normalize
  | frameNormalize | frameCounter (destination : Bool) | frameDual | frameInitialize
  | frameMetadata (lane : Bool) | frameEntered
  deriving DecidableEq

def callerCode : Caller → WordHashCallerIR.Code
  | .argument => WordHashCallerIR.argumentCode
  | .bankReturn => WordHashInteriorBankCost.returnCode
  | .portsLoad => WordHashInteriorPorts.loadCode
  | .save => WordHashCallerIR.saveCode
  | .restore => WordHashCallerIR.restoreCode
  | .returnOutput => WordHashCallerIR.returnCode
  | .commit => WordHashCallerIR.commitCode
  | .normalize => WordHashCallerIR.normalizeCode
  | .frameNormalize => WordHashCallerIR.lift WordHashResidentLifecycle.normalizeCode
  | .frameCounter destination => WordHashCallerIR.lift (WordHashResidentLifecycle.counterCode destination)
  | .frameDual => WordHashCallerIR.lift WordHashABIResidentCore.dualCode
  | .frameInitialize => WordHashCallerIR.lift WordHashResidentLifecycle.initializeCode
  | .frameMetadata lane => WordHashCallerIR.lift (WordHashResidentLifecycle.metadataCode lane)
  | .frameEntered => WordHashCallerIR.lift WordHashInteriorPreparation.enteredCode

def callers : List Caller := [.argument,.bankReturn,.portsLoad,.save,.restore,.returnOutput,.commit,.normalize,
  .frameNormalize,.frameCounter false,.frameCounter true,.frameDual,.frameInitialize,.frameMetadata false,.frameMetadata true,.frameEntered]

theorem callers_complete (entry : Caller) : entry∈callers := by
  cases entry <;> first | decide | (rename_i lane;cases lane <;> decide)

inductive Entry where
  | kernel (kernel : WordHashBankFootprint.Kernel)
  | caller (entry : Caller)
  | cursor | eraseTail | setup (destination : Bool) | refresh (destination : Bool)
  deriving DecidableEq

def source : Entry → Source
  | .kernel kernel => .ABI (WordHashInteriorLanguage.program (WordHashBankFootprint.code kernel))
  | .caller entry => .caller (callerCode entry)
  | .cursor => .ABI (WordHashInteriorLanguage.program WordHashInteriorControlCost.cursorCode)
  | .eraseTail => .ABI (WordHashInteriorLanguage.program WordHashInteriorErase.tailCode)
  | .setup destination => .ABI (WordHashABICallSetup.program destination)
  | .refresh destination => .ABI (WordHashABIBank.refreshCode destination)

def inventory : List Entry := WordHashBankFootprint.inventory.map Entry.kernel ++ callers.map Entry.caller ++
  [.cursor,.eraseTail,.setup false,.setup true,.refresh false,.refresh true]

theorem inventory_complete (entry : Entry) : entry∈inventory := by
  cases entry with
  | kernel kernel =>
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨kernel,WordHashBankFootprint.inventory_complete kernel,rfl⟩
  | caller entry =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨entry,callers_complete entry,rfl⟩
  | cursor | eraseTail => simp [inventory]
  | setup destination | refresh destination => cases destination <;> simp [inventory]

theorem inventory_length : inventory.length=49 := rfl

def total (measure : Entry → Nat) : List Entry → Nat
  | [] => 1
  | entry::rest => measure entry+total measure rest

theorem member_total (measure : Entry → Nat) (entries : List Entry) (entry : Entry) (member : entry∈entries) :
    measure entry≤total measure entries := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same|later
    · subst entry;dsimp only [total];omega
    · have h:=ih later;dsimp only [total];omega

def codeCapacity : Nat := total (fun entry=>WordHashCommonSource.size (source entry)) inventory
def scratchCapacity : Nat := total (fun entry=>WordHashCommonSource.scratch (source entry)) inventory

theorem source_size (entry : Entry) : WordHashCommonSource.size (source entry)≤codeCapacity :=
  member_total (fun item=>WordHashCommonSource.size (source item)) _ _ (inventory_complete entry)

theorem source_scratch (entry : Entry) : WordHashCommonSource.scratch (source entry)≤scratchCapacity :=
  member_total (fun item=>WordHashCommonSource.scratch (source item)) _ _ (inventory_complete entry)

-- One layout for all 49 actual compiled source forms. This is a common
-- transient invocation area, not a proof of persistent global code placement.
def layout (dataWidth : Nat) : WordHashCommonLayout.Layout :=
  ⟨dataWidth,dataWidth+codeCapacity+8,scratchCapacity,codeCapacity⟩

theorem source_fits (dataWidth : Nat) (entry : Entry) : WordHashCommonSource.size (source entry)<2^(layout dataWidth).addressWidth := by
  have hs:=source_size entry
  have hp:=WordHashCompiledDispatch.address_fits (WordHashCommonSource.compile dataWidth (source entry))
  have hw : WordHashCompiledDispatch.addressWidth (WordHashCommonSource.compile dataWidth (source entry))≤(layout dataWidth).addressWidth := by
    dsimp only [WordHashCompiledDispatch.addressWidth,layout]
    rw [WordHashCommonSource.compiled_size]
    omega
  have hm:=WordHashCommonWord.power_mono hw
  rw [WordHashCommonSource.compiled_size] at hp
  exact Nat.lt_of_lt_of_le hp hm

theorem common_width (dataWidth : Nat) : WordHashCommonLayout.width (layout dataWidth)=2*dataWidth+7*codeCapacity+scratchCapacity+108 := by
  dsimp only [WordHashCommonLayout.width,layout];omega

theorem private_words (dataWidth : Nat) : WordHashCommonLayout.privateWords (layout dataWidth)=6*codeCapacity+scratchCapacity+84 := rfl

theorem common_width_linear (dataWidth : Nat) (positive : 0<dataWidth) :
    WordHashCommonLayout.width (layout dataWidth)≤(2+7*codeCapacity+scratchCapacity+108)*dataWidth := by
  have hm:=Nat.mul_le_mul_left (7*codeCapacity+scratchCapacity+108) (show 1≤dataWidth by omega)
  simp only [Nat.mul_one] at hm
  rw [common_width,show 2+7*codeCapacity+scratchCapacity+108=2+(7*codeCapacity+scratchCapacity+108) by omega,Nat.add_mul]
  omega

theorem invoke_source (dataWidth : Nat) (entry : Entry) (memory : Memory (layout dataWidth)) (state : Typed (layout dataWidth))
    (h : Rep (layout dataWidth) memory state) :
    WordHashCommonFrontends.project (layout dataWidth)
      (WordHashCommonInvoke.invoke (layout dataWidth) (WordHashCommonSource.compile dataWidth (source entry)) memory)=
      (WordHashCommonSource.reference (source entry) state.core.store).1 :=
  WordHashCommonSource.native_correct (layout dataWidth) (source entry) memory state h
    (source_scratch entry) (source_size entry) (source_fits dataWidth entry)

theorem invoke_kernel (dataWidth : Nat) (kernel : WordHashBankFootprint.Kernel)
    (memory : Memory (layout dataWidth)) (state : Typed (layout dataWidth)) (h : Rep (layout dataWidth) memory state) :
    WordHashCommonFrontends.project (layout dataWidth)
      (WordHashCommonInvoke.invoke (layout dataWidth)
        (WordHashCompiledBody.compile dataWidth (WordHashInteriorLanguage.program (WordHashBankFootprint.code kernel))) memory)=
      (WordHashSourcePreparation.wordProgram (WordHashBankFootprint.code kernel) state.core.store).1 := by
  have hc:=invoke_source dataWidth (.kernel kernel) memory state h
  change _=(WordHashSourcePreparation.ABI (WordHashInteriorLanguage.program (WordHashBankFootprint.code kernel)) state.core.store).1 at hc
  rw [WordHashSourcePreparation.ABI_erasure] at hc
  rw [WordHashSourcePreparation.word_erasure]
  exact hc

end DynamicLexBFS.WordHashCommonFamily
