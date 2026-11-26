module
public import SparseEndpointInsert

@[expose] public section


set_option autoImplicit false

/-! Extending a range changes its upper index through the executed
erase/insert writes. The old range start remains in the same position. -/
namespace DynamicLexBFS.SparseExtendEndpoints
open SparseIntervalPool SparseEndpointIndex

theorem update (ends upper : Nat → Option Nat) (pre post : List Nat) (key oldUpper newUpper : Nat)
    (hm : Rep ends upper (pre++key::post)) (hk : key∉pre++post)
    (hu : upper key=some oldUpper) (hn : ends newUpper=none) :
    Rep (set (set ends oldUpper none) newUpper (some key))
      (set upper key (some newUpper)) (pre++key::post) := by
  have hremoved := erase ends upper pre post key oldUpper hm hk hu
  have hnone : set ends oldUpper none newUpper=none := by
    by_cases he : newUpper=oldUpper
    · subst newUpper; exact set_same _ _ _
    · rw [set_other _ _ _ _ he]; exact hn
  have hout := SparseEndpointInsert.insert (set ends oldUpper none) (set upper key none)
    pre post key newUpper hremoved hnone hk
  rw [SparseEndpointInsert.set_shadow] at hout
  exact hout

theorem endpoints (state : State) (live pre post : List Nat) (key upper : Nat) (range : Range)
    (hm : SparseIntervalModel.Model state live (pre++key::post)) (hr : state.ranges key=some range)
    (hn : state.ends upper=none) :
    SparseIntervalModel.Endpoints (extend state key upper).1 (pre++key::post) := by
  apply (endpoints_view _ _).mpr
  have hv := (endpoints_view state _).mp hm.endpoints
  have hu : SparseIntervalViews.uppers state key=some range.upper :=
    (upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩
  have hk : key∉pre++post := by
    have hnot := SparseIndexedFrames.removed_outside _ key pre post hm.links
    exact fun h => hnot (List.mem_cons_of_mem 0 h)
  have hout := update state.ends (SparseIntervalViews.uppers state) pre post key range.upper upper hv hk hu hn
  change Rep (extend state key upper).1.ends (SparseIntervalViews.uppers (extend state key upper).1) _
  rw [SparseEndpointViews.extend_endpoints,hr]
  rw [(SparseIntervalViews.extend_view state key upper).2.2,hr]
  exact hout

end DynamicLexBFS.SparseExtendEndpoints
