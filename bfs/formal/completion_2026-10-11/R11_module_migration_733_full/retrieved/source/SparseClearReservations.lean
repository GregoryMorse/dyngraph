module
public import SparseListRemove

@[expose] public section


set_option autoImplicit false

/-! Clearing one reserved bit removes exactly that distinct address.
All remaining reservations retain their established capacity bounds. -/
namespace DynamicLexBFS.SparseClearReservations
open SparseGeometry SparseIntervalPool

theorem clear (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (pre post starts : List Nat) (key : Nat)
    (hm : Model capacity reserved upper (pre++key::post) starts) :
    (pre++post).Nodup ∧
      (∀ query, set reserved key false query=true ↔ query∈pre++post) ∧
      (∀ query∈pre++post, 1≤query ∧ query≤capacity) := by
  have hmissing := SparseListRemove.missing pre post key hm.liveNodup
  refine ⟨SparseListRemove.nodup pre post key hm.liveNodup,?_,?_⟩
  · intro query
    by_cases he : query=key
    · subst query
      simp only [set_same,Bool.false_eq_true,hmissing]
    · simpa only [SparseIntervalPool.set,ite_eq_right he,List.mem_append,List.mem_cons,he,false_or,ite_false]
        using hm.liveFields query
  · intro query hq
    exact hm.liveBounds query ((SparseListRemove.member pre post key query hm.liveNodup).mp hq).1

end DynamicLexBFS.SparseClearReservations
