module
public import SparseIntervalModel

@[expose] public section


set_option autoImplicit false

/-! Neighbor-record presence follows from the maintained partition and
the intrusive-list invariant, including the null sentinel case. -/
namespace DynamicLexBFS.SparseRangeLinks
open SparseIntervalPool SparseIntervalModel

theorem present (state : State) (live starts : List Nat) (hm : Model state live starts)
    (key : Nat) (hk : key∈starts) : ∃ range, state.ranges key=some range := by
  have hs := (hm.partition.rangeFields key).mpr hk
  cases he : state.ranges key with
  | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hs
  | some range => exact ⟨range,rfl⟩

theorem neighbors (state : State) (live starts : List Nat) (hm : Model state live starts)
    (key : Nat) (range : Range) (hk : key∈starts) (hr : state.ranges key=some range) :
    (range.previous=0 ∨ ∃ node, state.ranges range.previous=some node) ∧
      (range.following=0 ∨ ∃ node, state.ranges range.following=some node) := by
  obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split key starts hk
  have hl : IndexedLinks.Rep (lift state (IndexedLinks.last 0 starts)) 0 (pre++key::post) := by
    rw [←horder]
    exact hm.links
  have hb := IndexedLinks.link_members (lift state (IndexedLinks.last 0 starts)) 0 key pre post hl
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds key hk
  have hz : key≠0 := by omega
  simp only [lift,ite_eq_right hz,hr,Option.map_some,Option.getD_some] at hb
  rw [←horder] at hb
  constructor
  · rcases List.mem_cons.mp hb.1 with he | hs
    · exact Or.inl he
    · exact Or.inr (present state live starts hm range.previous hs)
  · rcases List.mem_cons.mp hb.2 with he | hs
    · exact Or.inl he
    · exact Or.inr (present state live starts hm range.following hs)

end DynamicLexBFS.SparseRangeLinks
