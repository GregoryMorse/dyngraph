module
public import WordHashPhysicalStepEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashProtectedStackCode
open WordHashCallerIR (Location)
open WordHashInteriorUnlinkCost (Instruction Source SavedField)
open WordHashPhysicalStack (State)

theorem save_supported (locations : List Location) :
    WordHashPhysicalStack.codeOnly (WordHashInteriorStepCost.saveCode locations) := by
  rw [WordHashPhysicalStack.step_save_code_equal]
  exact WordHashPhysicalStack.save_only locations

theorem restore_supported (locations : List Location) :
    WordHashPhysicalStack.codeOnly (WordHashInteriorStepCost.restoreCode locations) := by
  rw [WordHashPhysicalStack.step_restore_code_equal]
  exact WordHashPhysicalStack.restore_only locations

theorem save_length (locations : List Location) :
    (WordHashInteriorStepCost.saveCode locations).length=locations.length := by
  induction locations with
  | nil => rfl
  | cons location rest ih =>
    simp only [WordHashInteriorStepCost.saveCode,List.length_append,List.length_cons,List.length_nil,ih]

theorem restore_length (locations : List Location) :
    (WordHashInteriorStepCost.restoreCode locations).length=2*locations.length := by
  induction locations with
  | nil => rfl
  | cons location rest ih =>
    simp only [WordHashInteriorStepCost.restoreCode,List.length_cons,ih]
    omega

theorem pop_heap {width : Nat} (base : Nat) (field : SavedField) (physical : State width) :
    (WordHashPhysicalStack.execute base (.pop field) physical).store.heap=physical.store.heap := by
  rw [WordHashPhysicalStack.execute_eq_direct]
  by_cases stopped : physical.sp.val=base <;>
    simp only [WordHashPhysicalStack.directExecute,stopped,ite_true,ite_false]

theorem write_heap {width : Nat} (base : Nat) (location : Location) (source : Source) (physical : State width) :
    (WordHashPhysicalStack.execute base (.write location source) physical).store.heap=physical.store.heap := by
  rw [WordHashPhysicalStack.execute_eq_direct]
  rfl

theorem restore_heap {width : Nat} (base : Nat) (locations : List Location) (physical : State width) :
    (WordHashPhysicalStack.run base (WordHashInteriorStepCost.restoreCode locations) physical).store.heap=physical.store.heap := by
  induction locations generalizing physical with
  | nil => rfl
  | cons location rest ih =>
    simp only [WordHashInteriorStepCost.restoreCode,WordHashPhysicalStack.run,ih,write_heap,pop_heap]

theorem allowance_value :
    56*(WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations).length+
      56*(WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations).length=13272 := by
  rw [save_length,restore_length,WordHashCallerLayout.location_count]

end DynamicLexBFS.WordHashProtectedStackCode
