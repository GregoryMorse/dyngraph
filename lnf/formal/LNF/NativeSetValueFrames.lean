module

public import LNF.Reducible.SourceNativeSetReads

public section

/-! Actual entry decoding transports through retained active pointer values.
NULL/dummy branches do not consult the object decoder. No desired current
table representation or arbitrary global decoder equality is an input. -/

set_option autoImplicit false
namespace LNF
open LNF.Reducible
universe u
variable {V : Type u}

theorem nativeSetEntryDecode_value_transport (dummy : Nat) (oldValue newValue : Nat → V) (pointer cached : Nat)
    (entry : PythonSetProbeEntry V) (decoded : nativeSetEntryDecode dummy oldValue pointer cached = some entry)
    (agreement : ∀ value identity hash, entry = .active value identity hash → newValue identity = oldValue identity) :
    nativeSetEntryDecode dummy newValue pointer cached = some entry := by
  unfold nativeSetEntryDecode at decoded ⊢
  split at decoded
  · rename_i zero
    rw [ite_eq_left zero]; exact decoded
  · rename_i nonzero
    rw [ite_eq_right nonzero]
    split at decoded
    · rename_i isDummy
      rw [ite_eq_left isDummy]; exact decoded
    · rename_i notDummy
      rw [ite_eq_right notDummy]
      split at decoded
      · rename_i sentinel
        rw [ite_eq_left sentinel]; exact decoded
      · rename_i notSentinel
        rw [ite_eq_right notSentinel]
        cases decoded
        rw [agreement _ _ _ rfl]

theorem nativeSetTableWords_value_transport (heap : NativeWordHeap) (dummy : Nat) (oldValue newValue : Nat → V)
    (table : Nat) (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy oldValue table entries)
    (agreement : ∀ slot, slot < entries.length → ∀ value pointer cached,
      sourceSetProbeArray entries slot = .active value pointer cached → newValue pointer = oldValue pointer) :
    NativeSetTableWords heap dummy newValue table entries := by
  intro slot inside
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetLoadEntry_words heap dummy oldValue table slot _ (represented slot inside)
  unfold nativeSetLoadEntry
  rw [keyRead, hashRead]
  simp only [Option.bind_some]
  exact nativeSetEntryDecode_value_transport dummy oldValue newValue pointer cached _ decoded (agreement slot inside)

end LNF
