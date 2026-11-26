import WordHashCompiledCaller
import WordHashPhysicalLoopCost
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCompiledCatalog
open WordHashLookupPacket
open WordHashBankFootprint (Kernel)
open WordHashCompiledBody (State)

def needs : List Kernel → Nat
  | [] => 0
  | head::rest => max (WordHashCompiledBody.need (WordHashInteriorLanguage.program (WordHashBankFootprint.code head))) (needs rest)

-- One fixed finite bank for every entry of the actual complete kernel inventory.
-- This does not place its immutable Program trees or their PC in shared RAM.
def scratch : Nat := max 2 (needs WordHashBankFootprint.inventory)

theorem member_need (entries : List Kernel) (entry : Kernel) (h : entry∈entries) :
    WordHashCompiledBody.need (WordHashInteriorLanguage.program (WordHashBankFootprint.code entry))≤needs entries := by
  induction entries with
  | nil => cases h
  | cons head rest ih =>
    rcases List.mem_cons.mp h with he|hr
    · subst entry;exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

theorem kernel_need (entry : Kernel) :
    WordHashCompiledBody.need (WordHashInteriorLanguage.program (WordHashBankFootprint.code entry))≤scratch := by
  exact Nat.le_trans (member_need _ entry (WordHashBankFootprint.inventory_complete entry)) (Nat.le_max_right _ _)

theorem needs_bound (entries : List Kernel) : needs entries≤WordHashPhysicalLoopCost.programBudget entries := by
  induction entries with
  | nil => change 0≤1;omega
  | cons head rest ih =>
    have hc:=WordHashCompiledBody.need_bound (WordHashInteriorLanguage.program (WordHashBankFootprint.code head))
    rw [WordHashInteriorLanguage.program_bound] at hc
    simp only [needs,WordHashPhysicalLoopCost.programBudget];omega

theorem scratch_bound : scratch≤max 2 WordHashPhysicalLoopCost.bankBudget := by
  have h:=needs_bound WordHashBankFootprint.inventory
  change needs WordHashBankFootprint.inventory≤WordHashPhysicalLoopCost.bankBudget at h
  unfold scratch;omega

theorem ABI_correct_cost {width : Nat} (code : WordHashMachineABI.Code)
    (state : State width (WordHashCompiledBody.need code)) :
    (WordHashCompiledBody.profile (WordHashCompiledBody.compile width code) state).1.store=WordHashFlatABI.run code state.store ∧
      (WordHashCompiledBody.profile (WordHashCompiledBody.compile width code) state).2≤16*(WordHashFlatABI.charged code state.store).2 := by
  exact ⟨(congrArg State.store (WordHashCompiledBody.profile_erasure _ _)).trans
    (WordHashCompiledBody.compile_correct _ _ (by omega)),WordHashCompiledBody.compile_cost _ _ (by omega)⟩

theorem caller_correct_cost {width : Nat} (code : WordHashCallerIR.Code) (state : State width 1) :
    (WordHashCompiledBody.profile (WordHashCompiledCaller.compile width code) state).1.store=WordHashFlatCaller.run code state.store ∧
      (WordHashCompiledBody.profile (WordHashCompiledCaller.compile width code) state).2≤16*(WordHashFlatCaller.charged code state.store).2 :=
  WordHashCompiledCaller.correct_cost _ _ (by omega)

def program (width : Nat) (entry : Kernel) := WordHashCompiledBody.compile width (WordHashInteriorLanguage.program (WordHashBankFootprint.code entry))

theorem kernel_correct_cost {width : Nat} (entry : Kernel) (state : State width scratch) :
    (WordHashCompiledBody.profile (program width entry) state).1.store=WordHashInteriorStore.run (WordHashBankFootprint.code entry) state.store ∧
      (WordHashCompiledBody.profile (program width entry) state).2≤16*(WordHashInteriorStore.charged (WordHashBankFootprint.code entry) state.store).2 := by
  exact WordHashCompiledBody.word_correct_cost _ _ (by have h:=kernel_need entry;omega)

theorem kernel_admitted (width : Nat) (entry : Kernel) : WordHashCompiledBody.Admitted (scratch+1) (program width entry) := by
  exact WordHashCompiledBody.compile_admitted _ _ _ (by have h:=kernel_need entry;omega)

theorem kernel_selected {width : Nat} (entry : Kernel) (state : State width scratch) :
    (WordHashCompiledBody.selected (program width entry) state).2=(WordHashInteriorStore.charged (WordHashBankFootprint.code entry) state.store).2 := by
  exact WordHashCompiledBody.compile_selected _ _ (by have h:=kernel_need entry;omega)

end DynamicLexBFS.WordHashCompiledCatalog
