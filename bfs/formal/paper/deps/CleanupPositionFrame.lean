module
public import CleanupBucketInput

@[expose] public section

/-! New suffix writes leave the old positions of remaining vertices intact.
Thus cleanup bucket reads can use the shared intermediate position store.
Clearing exactly the dead old vertices then gives the established final
position replacement, even though that earlier program clears first. -/
namespace DynamicLexBFS.CleanupPositionFrame
open Completion CleanupBuckets CleanupBucketIndex CleanupResidue
variable {α : Type}

theorem fill_congr (left right : α → Option Nat) (xs : List α) (state : RankStore.Store α)
    (he : ∀ v ∈ xs, left v = right v) : fill left xs state = fill right xs state := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih =>
    have hv := he v (by simp)
    have ht : ∀ w ∈ vs, left w = right w := fun w hw => he w (List.mem_cons_of_mem v hw)
    cases hk : right v with
    | none => simp only [fill,hv,hk,ih state ht]
    | some i => simp only [fill,hv,hk,ih (RankStore.put state i (some v)) ht]

theorem build_congr (left right : α → Option Nat) (xs : List α) (n : Nat)
    (he : ∀ v ∈ xs, left v = right v) : build left xs n = build right xs n := by
  simp only [build,fill_congr left right xs _ he]

variable [DecidableEq α]

theorem written_residue (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (current : OrderCore.State α) (hm : OrderCore.Model E r V (pre ++ suffix) current)
    (hr : r ∈ V) (hn : V.Nodup) (old : PositionStore.Store α) (time : Nat)
    (v : α) (hv : v ∈ (read current).1) :
    (PositionStore.writeFrom old time suffix).1 v = old v := by
  have hmem := (read_members E r V (pre ++ suffix) current hm hr hn v).mp hv
  have hnot : v ∉ suffix := fun hh => hmem.2 (List.mem_append_right pre hh)
  rw [PositionStore.write_value old time suffix (List.nodup_append.mp hm.rooted.2.1).2.1 v,ite_eq_right hnot]

theorem shared_bucket_reads (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (current : OrderCore.State α) (hm : OrderCore.Model E r V (pre ++ suffix) current)
    (hr : r ∈ V) (hn : V.Nodup) (old : PositionStore.Store α) (time T n : Nat) :
    build (key (PositionStore.writeFrom old time suffix).1 T) (read current).1 n =
      build (key old T) (read current).1 n := by
  apply build_congr
  intro v hv
  unfold key
  rw [written_residue E r V pre suffix current hm hr hn old time v hv]

theorem clear_after_write (old : PositionStore.Store α) (T : Nat) (post suffix dead : List α)
    (hn : suffix.Nodup) (hd : ∀ v, v ∈ dead ↔ v ∈ post ∧ v ∉ suffix) :
    (PositionStore.clear (PositionStore.writeFrom old (T+1) suffix).1 dead).1 =
      (PositionStore.replace old T post suffix).1 := by
  funext v
  simp only [PositionStore.replace,PositionStore.clear_value]
  rw [PositionStore.write_value _ _ suffix hn v,PositionStore.write_value _ _ suffix hn v,
    PositionStore.clear_value]
  by_cases hp : v ∈ post <;> by_cases hs : v ∈ suffix <;> simp [hd v,hp,hs]

end DynamicLexBFS.CleanupPositionFrame
