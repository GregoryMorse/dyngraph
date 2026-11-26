module
public import WordHashCommonPrimitiveFootprint

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveCallBudget
open WordHashCommonSource (Source)
open WordHashCommonLayout (Layout)

def sourceBound : Source → Nat
  | .ABI code => WordHashMachineABI.bound code
  | .caller code => WordHashCallerIR.bound code

theorem selected_bound (layout : Layout) (source : Source) (state : WordHashCommonRAM.Typed layout)
    (scratch : WordHashCommonSource.scratch source≤layout.slots) :
    (WordHashCompiledBody.selected (WordHashCommonSource.compile layout.dataWidth source) state.core).2≤sourceBound source := by
  cases source with
  | ABI code =>
    change (WordHashCompiledBody.selected (WordHashCompiledBody.compile layout.dataWidth code) state.core).2≤WordHashMachineABI.bound code
    have hs : WordHashCompiledBody.need code≤layout.slots+1 := Nat.le_trans scratch (Nat.le_succ _)
    rw [WordHashCompiledBody.compile_selected code state.core hs]
    exact WordHashFlatABI.work_bound code state.core.store
  | caller code =>
    change (WordHashCompiledBody.selected (WordHashCompiledCaller.compile layout.dataWidth code) state.core).2≤WordHashCallerIR.bound code
    have hs : 2≤layout.slots+1 := by change 1≤layout.slots at scratch;omega
    rw [WordHashCompiledCaller.compile_selected code state.core hs]
    exact WordHashFlatCaller.work_bound code state.core.store

def familyWork : Nat := WordHashCommonFamily.total (fun entry=>sourceBound (WordHashCommonFamily.source entry)) WordHashCommonFamily.inventory

theorem source_family_bound (entry : WordHashCommonFamily.Entry) : sourceBound (WordHashCommonFamily.source entry)≤familyWork :=
  WordHashCommonFamily.member_total (fun item=>sourceBound (WordHashCommonFamily.source item)) _ _ (WordHashCommonFamily.inventory_complete entry)

theorem selected_family_bound (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth)) :
    (WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) state.core).2≤familyWork :=
  Nat.le_trans (selected_bound (WordHashCommonFamily.layout dataWidth) (WordHashCommonFamily.source entry) state
    (WordHashCommonFamily.source_scratch entry)) (source_family_bound entry)

-- This is a constructed Nat independent of width, state and selected entry.
-- It counts literal installation/control/run, not descriptor generation.
def allowance : Nat := 18*WordHashCommonFamily.codeCapacity+87*familyWork+17

theorem installed_call_uniform (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (machine : WordHashCommonPrimitive.Machine (WordHashCommonFamily.layout dataWidth))
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) machine.memory logical) :
    (WordHashCommonPrimitiveInstalledCall.profile (WordHashCommonFamily.layout dataWidth)
      (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) machine).2≤allowance := by
  have hc:=(WordHashCommonPrimitiveInstalledCall.family_cost dataWidth entry machine logical h).2
  change (WordHashCommonPrimitiveInstalledCall.profile (WordHashCommonFamily.layout dataWidth)
    (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) machine).2≤
      18*WordHashCommonFamily.codeCapacity+
        87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) logical.core).2+17 at hc
  have hb:=selected_family_bound dataWidth entry logical
  have hm:=Nat.mul_le_mul_left 87 hb
  unfold allowance
  omega

theorem installed_access_bound (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (machine : WordHashCommonPrimitive.Machine (WordHashCommonFamily.layout dataWidth)) :
    (WordHashCommonPrimitiveFootprint.accesses
      (WordHashCommonPrimitiveInstall.ready (WordHashCommonFamily.layout dataWidth)
        (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))) machine).length≤
      6*WordHashCommonFamily.codeCapacity+3 := by
  have hl:=WordHashCommonPrimitiveFootprint.ready_access_length (WordHashCommonFamily.layout dataWidth)
    (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) machine
  have he:=WordHashCommonSource.compiled_size dataWidth (WordHashCommonFamily.source entry)
  have hs:=Nat.le_trans (Nat.le_of_eq he) (WordHashCommonFamily.source_size entry)
  exact Nat.le_trans (Nat.le_of_eq hl) (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hs) 3)

end DynamicLexBFS.WordHashCommonPrimitiveCallBudget
