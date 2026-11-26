module
public import SparseEndpointInsert
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! A reserved address cannot already be a free start or a free upper
endpoint. These facts discharge the actual release insertion guards. -/
namespace DynamicLexBFS.SparseLiveRanges
open SparseIntervalPool SparseIntervalModel

theorem not_start (state : State) (live starts : List Nat) (hm : Model state live starts)
    (handle : Nat) (hlive : state.live handle=true) : handle∉starts := by
  intro hs
  obtain ⟨range,hr,_,hspan,_⟩ := hm.partition.rangeBounds handle hs
  have hupper : SparseIntervalViews.uppers state handle=some range.upper :=
    (SparseEndpointIndex.upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩
  have hf := SparseGeometryFacts.covered_free state.capacity state.live
    (SparseIntervalViews.uppers state) live starts (SparseGeometry.project _ _ _ hm.partition)
    handle range.upper handle hs hupper (Nat.le_refl _) hspan
  rw [hlive] at hf
  cases hf

theorem range_none (state : State) (live starts : List Nat) (hm : Model state live starts)
    (handle : Nat) (hlive : state.live handle=true) : state.ranges handle=none := by
  have hnot := not_start state live starts hm handle hlive
  cases hr : state.ranges handle with
  | none => rfl
  | some range =>
    have hp : (state.ranges handle).isSome=true := by rw [hr]; rfl
    exact False.elim (hnot ((hm.partition.rangeFields handle).mp hp))

theorem endpoint_none (state : State) (live starts : List Nat) (hm : Model state live starts)
    (handle : Nat) (hlive : state.live handle=true) : state.ends handle=none := by
  have hb := hm.partition.liveBounds handle ((hm.partition.liveFields handle).mp hlive)
  cases he : state.ends handle with
  | none => rfl
  | some start =>
    obtain ⟨range,hs,hr,hu⟩ := (hm.endpoints handle start).mp he
    obtain ⟨node,hlookup,_,hspan,_⟩ := hm.partition.rangeBounds start hs
    have hid : range=node := Option.some.inj (hr.symm.trans hlookup)
    rw [←hid,hu] at hspan
    have hf := (hm.partition.covers handle hb.1 hb.2).mpr
      ⟨start,hs,range,hr,hspan,by rw [hu]; exact Nat.le_refl _⟩
    rw [hlive] at hf
    cases hf

theorem insert_endpoints (state : State) (live starts : List Nat) (hm : Model state live starts)
    (handle : Nat) (hlive : state.live handle=true) :
    Endpoints (insertRange state handle).1 (handle::starts) := by
  apply (SparseEndpointIndex.endpoints_view _ _).mpr
  have hv := (SparseEndpointIndex.endpoints_view state starts).mp hm.endpoints
  have hout := SparseEndpointInsert.insert state.ends (SparseIntervalViews.uppers state)
    [] starts handle handle hv (endpoint_none state live starts hm handle hlive)
    (not_start state live starts hm handle hlive)
  change SparseEndpointIndex.Rep (insertRange state handle).1.ends
    (SparseIntervalViews.uppers (insertRange state handle).1) _
  rw [SparseEndpointViews.insert_endpoints,(SparseIntervalViews.insert_view state handle).2.2]
  exact hout

end DynamicLexBFS.SparseLiveRanges
