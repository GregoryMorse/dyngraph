module
public import SparseEndpointIndex

@[expose] public section


set_option autoImplicit false

/-! Endpoint insertion and replacement follow the actual point writes;
no enumeration or supplied output-index invariant is used. -/
namespace DynamicLexBFS.SparseEndpointInsert
open SparseIntervalPool SparseEndpointIndex

theorem set_shadow {α : Type} (table : Nat → α) (key : Nat) (first final : α) :
    set (set table key first) key final=set table key final := by
  funext query
  by_cases he : query=key <;> simp only [SparseIntervalPool.set,he,ite_true,ite_false]

theorem insert (ends upper : Nat → Option Nat) (pre post : List Nat) (fresh endpoint : Nat)
    (hm : Rep ends upper (pre++post)) (he : ends endpoint=none) (hf : fresh∉pre++post) :
    Rep (set ends endpoint (some fresh)) (set upper fresh (some endpoint)) (pre++fresh::post) := by
  intro other start
  constructor
  · intro hnew
    by_cases ho : other=endpoint
    · subst other
      rw [set_same] at hnew
      have hs : fresh=start := Option.some.inj hnew
      subst start
      exact ⟨by simp,set_same _ _ _⟩
    · rw [set_other _ _ _ _ ho] at hnew
      obtain ⟨hs,hu⟩ := (hm other start).mp hnew
      have hsf : start≠fresh := fun h => hf (h ▸ hs)
      refine ⟨?_,?_⟩
      · simpa only [List.mem_append,List.mem_cons,hsf,false_or] using hs
      · rw [set_other _ _ _ _ hsf]
        exact hu
  · rintro ⟨hs,hu⟩
    by_cases hsf : start=fresh
    · subst start
      rw [set_same] at hu
      have ho : endpoint=other := Option.some.inj hu
      subst other
      exact set_same _ _ _
    · have holdMember : start∈pre++post := by
        simpa only [List.mem_append,List.mem_cons,hsf,false_or] using hs
      rw [set_other _ _ _ _ hsf] at hu
      have hold := (hm other start).mpr ⟨holdMember,hu⟩
      have ho : other≠endpoint := by
        intro h
        subst other
        rw [he] at hold
        cases hold
      rw [set_other _ _ _ _ ho]
      exact hold

theorem replace (ends upper : Nat → Option Nat) (pre post : List Nat) (old fresh endpoint : Nat)
    (hm : Rep ends upper (pre++old::post)) (ho : old∉pre++post) (hf : fresh∉pre++post)
    (hu : upper old=some endpoint) :
    Rep (set ends endpoint (some fresh)) (set (set upper old none) fresh (some endpoint))
      (pre++fresh::post) := by
  have hremoved := erase ends upper pre post old endpoint hm ho hu
  have hnone : set ends endpoint none endpoint=none := set_same _ _ _
  have hout := insert (set ends endpoint none) (set upper old none) pre post fresh endpoint hremoved hnone hf
  rw [set_shadow] at hout
  exact hout

theorem shift_endpoints (state : State) (live pre post : List Nat) (old fresh : Nat) (range : Range)
    (hm : SparseIntervalModel.Model state live (pre++old::post)) (hr : state.ranges old=some range)
    (hf : fresh∉pre++post) :
    SparseIntervalModel.Endpoints (shift state old fresh range).1 (pre++fresh::post) := by
  apply (endpoints_view _ _).mpr
  have hv := (endpoints_view state _).mp hm.endpoints
  have hu : SparseIntervalViews.uppers state old=some range.upper :=
    (upper_lookup _ _ _).mpr ⟨range,hr,rfl⟩
  have ho : old∉pre++post := by
    have hnot := SparseIndexedFrames.removed_outside _ old pre post hm.links
    exact fun h => hnot (List.mem_cons_of_mem 0 h)
  have hout := replace state.ends (SparseIntervalViews.uppers state) pre post old fresh range.upper hv ho hf hu
  change Rep (shift state old fresh range).1.ends (SparseIntervalViews.uppers (shift state old fresh range).1) _
  rw [SparseEndpointViews.shift_endpoints,(SparseIntervalViews.shift_view state old fresh range).2.2]
  exact hout

end DynamicLexBFS.SparseEndpointInsert
