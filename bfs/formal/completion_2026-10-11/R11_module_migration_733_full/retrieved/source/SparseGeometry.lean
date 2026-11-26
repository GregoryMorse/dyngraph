module
public import SparseEndpointIndex

@[expose] public section


set_option autoImplicit false

/-! Geometry projects only the upper endpoint of each actual range.
The two conversions retain every partition hypothesis and conclusion;
link and reverse-index invariants are proved separately on full states. -/
namespace DynamicLexBFS.SparseGeometry
open SparseIntervalPool SparseIntervalViews

structure Model (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live starts : List Nat) : Prop where
  liveNodup : live.Nodup
  startsNodup : starts.Nodup
  liveFields : ∀ key, reserved key=true ↔ key∈live
  rangeFields : ∀ key, (upper key).isSome=true ↔ key∈starts
  liveBounds : ∀ key∈live, 1≤key ∧ key≤capacity
  rangeBounds : ∀ key∈starts, ∃ high, upper key=some high ∧
    1≤key ∧ key≤high ∧ high≤capacity
  separation : ∀ left∈starts, ∀ right∈starts, ∀ lowHigh highHigh,
    upper left=some lowHigh → upper right=some highHigh →
    left<right → lowHigh+1<right
  covers : ∀ key, 1≤key → key≤capacity →
    (reserved key=false ↔ ∃ start∈starts, ∃ high,
      upper start=some high ∧ start≤key ∧ key≤high)

theorem upper_presence (state : State) (key : Nat) :
    (uppers state key).isSome=(state.ranges key).isSome := by
  cases hr : state.ranges key <;> simp only [uppers,hr,Option.map_none,Option.map_some] <;> rfl

theorem project (state : State) (live starts : List Nat)
    (hm : SparseIntervalAccounting.Partition state live starts) :
    Model state.capacity state.live (uppers state) live starts := by
  refine ⟨hm.liveNodup,hm.startsNodup,hm.liveFields,?_,hm.liveBounds,?_,?_,?_⟩
  · intro key
    rw [upper_presence]
    exact hm.rangeFields key
  · intro key hk
    obtain ⟨range,hr,hp,hl,hc⟩ := hm.rangeBounds key hk
    exact ⟨range.upper,(SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hleft hright hless
    obtain ⟨lnode,hlr,hlu⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hleft
    obtain ⟨rnode,hrr,hru⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hright
    have hb := hm.separation left hl right hr lnode rnode hlr hrr hless
    rw [hlu] at hb
    exact hb
  · intro key hp hc
    constructor
    · intro hf
      obtain ⟨start,hs,range,hr,hl,hu⟩ := (hm.covers key hp hc).mp hf
      exact ⟨start,hs,range.upper,(SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩,hl,hu⟩
    · rintro ⟨start,hs,high,hr,hl,hu⟩
      obtain ⟨range,hlookup,he⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hr
      apply (hm.covers key hp hc).mpr
      refine ⟨start,hs,range,hlookup,hl,?_⟩
      rw [he]
      exact hu

theorem restore (state : State) (live starts : List Nat)
    (hm : Model state.capacity state.live (uppers state) live starts) :
    SparseIntervalAccounting.Partition state live starts := by
  refine ⟨hm.liveNodup,hm.startsNodup,hm.liveFields,?_,hm.liveBounds,?_,?_,?_⟩
  · intro key
    rw [←upper_presence]
    exact hm.rangeFields key
  · intro key hk
    obtain ⟨high,hr,hp,hl,hc⟩ := hm.rangeBounds key hk
    obtain ⟨range,hlookup,he⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hr
    refine ⟨range,hlookup,hp,?_,?_⟩
    · rw [he]; exact hl
    · rw [he]; exact hc
  · intro left hl right hr lnode rnode hleft hright hless
    exact hm.separation left hl right hr lnode.upper rnode.upper
      ((SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨lnode,hleft,rfl⟩)
      ((SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨rnode,hright,rfl⟩) hless
  · intro key hp hc
    constructor
    · intro hf
      obtain ⟨start,hs,high,hr,hl,hu⟩ := (hm.covers key hp hc).mp hf
      obtain ⟨range,hlookup,he⟩ := (SparseEndpointIndex.upper_lookup _ _ _).mp hr
      apply Exists.intro start
      refine ⟨hs,range,hlookup,hl,?_⟩
      rw [he]
      exact hu
    · rintro ⟨start,hs,range,hr,hl,hu⟩
      exact (hm.covers key hp hc).mpr
        ⟨start,hs,range.upper,(SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩,hl,hu⟩

end DynamicLexBFS.SparseGeometry
