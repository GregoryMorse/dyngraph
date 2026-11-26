module
public import SparseIntervalModel
public import SparseEndpointViews
public import SparseIndexedFrames

@[expose] public section


set_option autoImplicit false

/-! The reverse endpoint index is maintained by executed indexed writes.
Deleting one range removes exactly its endpoint and its start record. -/
namespace DynamicLexBFS.SparseEndpointIndex
open SparseIntervalPool SparseIntervalViews

def Rep (ends upper : Nat → Option Nat) (starts : List Nat) : Prop :=
  ∀ endpoint start, ends endpoint=some start ↔ start∈starts ∧ upper start=some endpoint

theorem upper_lookup (state : State) (start endpoint : Nat) :
    uppers state start=some endpoint ↔
      ∃ range, state.ranges start=some range ∧ range.upper=endpoint := by
  constructor
  · intro hu
    cases hr : state.ranges start with
    | none =>
      have hnone : (none : Option Nat)=some endpoint := by
        simpa only [uppers,hr,Option.map_none] using hu
      cases hnone
    | some range =>
      refine ⟨range,rfl,?_⟩
      have he : some range.upper=some endpoint := by
        simpa only [uppers,hr,Option.map_some] using hu
      exact Option.some.inj he
  · rintro ⟨range,hr,he⟩
    simp only [uppers,hr,Option.map_some,he]

theorem endpoints_view (state : State) (starts : List Nat) :
    SparseIntervalModel.Endpoints state starts ↔ Rep state.ends (uppers state) starts := by
  constructor
  · intro hm endpoint start
    constructor
    · intro he
      obtain ⟨range,hs,hr,hu⟩ := (hm endpoint start).mp he
      exact ⟨hs,(upper_lookup state start endpoint).mpr ⟨range,hr,hu⟩⟩
    · rintro ⟨hs,hu⟩
      obtain ⟨range,hr,he⟩ := (upper_lookup state start endpoint).mp hu
      exact (hm endpoint start).mpr ⟨range,hs,hr,he⟩
  · intro hm endpoint start
    constructor
    · intro he
      obtain ⟨hs,hu⟩ := (hm endpoint start).mp he
      obtain ⟨range,hr,he⟩ := (upper_lookup state start endpoint).mp hu
      exact ⟨range,hs,hr,he⟩
    · rintro ⟨range,hs,hr,he⟩
      exact (hm endpoint start).mpr ⟨hs,(upper_lookup state start endpoint).mpr ⟨range,hr,he⟩⟩

theorem erase (ends upper : Nat → Option Nat) (pre post : List Nat) (key endpoint : Nat)
    (hm : Rep ends upper (pre++key::post)) (hk : key∉pre++post)
    (hu : upper key=some endpoint) :
    Rep (set ends endpoint none) (set upper key none) (pre++post) := by
  have hkey : ends endpoint=some key := (hm endpoint key).mpr ⟨by simp,hu⟩
  intro other start
  constructor
  · intro he
    have ho : other≠endpoint := by
      intro heq
      subst other
      rw [set_same] at he
      cases he
    rw [set_other _ _ _ _ ho] at he
    obtain ⟨hs,hupper⟩ := (hm other start).mp he
    have hsk : start≠key := by
      intro heq
      subst start
      rw [hu] at hupper
      have hid := Option.some.inj hupper
      exact ho hid.symm
    refine ⟨?_,?_⟩
    · simpa only [List.mem_append,List.mem_cons,hsk,false_or] using hs
    · rw [set_other _ _ _ _ hsk]
      exact hupper
  · rintro ⟨hs,hupper⟩
    have hsk : start≠key := fun he => hk (he ▸ hs)
    rw [set_other _ _ _ _ hsk] at hupper
    have hmem : start∈pre++key::post := by
      simpa only [List.mem_append,List.mem_cons,hsk,false_or] using hs
    have hold := (hm other start).mpr ⟨hmem,hupper⟩
    have ho : other≠endpoint := by
      intro heq
      subst other
      exact hsk (Option.some.inj (hold.symm.trans hkey))
    rw [set_other _ _ _ _ ho]
    exact hold

theorem unlink_endpoints (state : State) (live pre post : List Nat) (key : Nat) (range : Range)
    (hm : SparseIntervalModel.Model state live (pre++key::post))
    (hr : state.ranges key=some range) :
    SparseIntervalModel.Endpoints (unlink state key range).1 (pre++post) := by
  apply (endpoints_view _ _).mpr
  have hv := (endpoints_view state _).mp hm.endpoints
  have hu : uppers state key=some range.upper :=
    (upper_lookup state key range.upper).mpr ⟨range,hr,rfl⟩
  have hk : key∉pre++post := by
    have hnot := SparseIndexedFrames.removed_outside _ key pre post hm.links
    exact fun h => hnot (List.mem_cons_of_mem 0 h)
  have hout := erase state.ends (uppers state) pre post key range.upper hv hk hu
  change Rep (unlink state key range).1.ends (uppers (unlink state key range).1) _
  rw [SparseEndpointViews.unlink_endpoints,(SparseIntervalViews.unlink_view state key range).2.2]
  exact hout

end DynamicLexBFS.SparseEndpointIndex
