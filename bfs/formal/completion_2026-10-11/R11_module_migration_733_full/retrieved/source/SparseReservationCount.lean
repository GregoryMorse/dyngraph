module
public import SparseIntervalModel

@[expose] public section


set_option autoImplicit false

/-! The reservation census is proof data computed from actual state.
It is not an allocator input, trace operation, or runtime enumeration. -/
namespace DynamicLexBFS.SparseReservationCount
open SparseIntervalPool SparseIntervalModel

def reserved (state : State) : List Nat := (List.range' 1 state.capacity).filter state.live

def count (state : State) : Nat := (reserved state).length

theorem nodup (state : State) : (reserved state).Nodup := by
  have hn : (List.range' 1 state.capacity).Nodup := List.nodup_range'
  exact List.Pairwise.filter state.live hn

theorem member (state : State) (live starts : List Nat) (hm : Model state live starts) (key : Nat) :
    key∈reserved state ↔ key∈live := by
  constructor
  · intro hk
    have hf := List.mem_filter.mp hk
    exact (hm.partition.liveFields key).mp hf.2
  · intro hk
    have hb := hm.partition.liveBounds key hk
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'_1.mpr ⟨hb.1,by omega⟩,(hm.partition.liveFields key).mpr hk⟩

theorem exact_count (state : State) (live starts : List Nat) (hm : Model state live starts) :
    count state=live.length := by
  have hleft := (nodup state).length_le_of_subset
    (fun key hk => (member state live starts hm key).mp hk)
  have hright := hm.partition.liveNodup.length_le_of_subset
    (fun key hk => (member state live starts hm key).mpr hk)
  exact Nat.le_antisymm hleft hright

end DynamicLexBFS.SparseReservationCount
