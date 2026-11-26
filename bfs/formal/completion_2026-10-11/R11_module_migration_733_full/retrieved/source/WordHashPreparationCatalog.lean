module
public import WordHashPreparationShape
public import WordHashBankFootprint

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparationCatalog
open WordHashBankFootprint (Kernel)

-- This inventory is the actual bank word-kernel inventory. Caller/front-end
-- ABI bodies require additional inventory and composition; they are not
-- silently included by the name of this constant.
def budget : List Kernel → Nat
  | [] => 1
  | head::rest => WordHashPreparationShape.wordSourceOverhead (WordHashBankFootprint.code head)+budget rest

theorem member_budget (entries : List Kernel) (entry : Kernel) (h : entry∈entries) :
    WordHashPreparationShape.wordSourceOverhead (WordHashBankFootprint.code entry)≤budget entries := by
  induction entries with
  | nil => cases h
  | cons head rest ih =>
    rcases List.mem_cons.mp h with he|hr
    · subst entry; unfold budget; omega
    · have ht:=ih hr; unfold budget; omega

def bankBudget : Nat := budget WordHashBankFootprint.inventory

theorem kernel_budget (entry : Kernel) :
    WordHashPreparationShape.wordSourceOverhead (WordHashBankFootprint.code entry)≤bankBudget :=
  member_budget _ entry (WordHashBankFootprint.inventory_complete entry)

theorem kernel_prepared_charge {width : Nat} (entry : Kernel) (store : WordHashFlatCaller.Store width) :
    (WordHashSourcePreparation.wordProgram (WordHashBankFootprint.code entry) store).2≤
      bankBudget+64*(WordHashInteriorStore.charged (WordHashBankFootprint.code entry) store).2 := by
  have h:=WordHashPreparationShape.word_fixed_source_charge (WordHashBankFootprint.code entry) store
  have hb:=kernel_budget entry
  exact Nat.le_trans h (Nat.add_le_add_right hb _)

end DynamicLexBFS.WordHashPreparationCatalog
