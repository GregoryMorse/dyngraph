module
public import HeadDelete
public import LevelValues

@[expose] public section

/-! Distance facts used while suffix fields are only selectively updated.
A settled prefix parent determines the child's new distance, even when
that child has not yet been selected by the resumed search. -/
namespace DynamicLexBFS.ParentDistanceFacts
open Completion ActualDistances SelectiveParentView
variable {α : Type} [DecidableEq α]

theorem first_facts (E : α → α → Bool) (r v p : α) (order : List α)
    (hf : ParentState.first E r order v = some p) : p ∈ order ∧ E p v = true ∧ v ≠ r := by
  have hv : v ≠ r := by intro he; simp [ParentState.first,he] at hf
  have hh : order.find? (fun q => E q v) = some p := by
    simpa only [ParentState.first,ite_eq_right hv] using hf
  exact ⟨List.mem_of_find?_eq_some hh,List.find?_some (p := fun q => E q v) hh,hv⟩

theorem reached_target (E : α → α → Bool) (r v p : α) (V pre tail : List α)
    (ho : RootedOrder E r V (pre ++ tail)) (hf : ParentState.first E r pre v = some p) :
    v ∈ pre ++ tail := by
  have hh := first_facts E r v p pre hf
  have hp : p ∈ pre ++ tail := List.mem_append_left _ hh.1
  exact (ho.2.2.1 v).mp (.step ((ho.2.2.1 p).mpr hp) hh.2.1)

theorem prefix_distance (E : α → α → Bool) (r v p : α) (V pre tail : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ tail))
    (hd : ShortestOn E r (pre ++ tail) d) (hf : ParentState.first E r pre v = some p) :
    d v = d p+1 := by
  have hh := first_facts E r v p pre hf
  have hv := reached_target E r v p V pre tail ho hf
  have hfull := ParentPrefixEdit.first_extend E r v p pre tail hf
  obtain ⟨q,hq,hlevel⟩ := parent_distance E r V (pre ++ tail) d hr hn ho hd v hv hh.2.2
  have he : q = p := Option.some.inj (hq.symm.trans hfull)
  simpa only [he] using hlevel

theorem stored_parent_level (E : α → α → Bool) (r v p : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup)
    (hp : state.values.parent v = some p) :
    state.values.level v = some (LevelValues.level state p+1) := by
  have hf : ParentState.first E r order v = some p :=
    (congrFun (parent_total E r V order state hm) v).symm.trans hp
  have hh := first_facts E r v p order hf
  have hv : v ∈ order := (hm.core.core.rooted.2.2.1 v).mp
    (.step ((hm.core.core.rooted.2.2.1 p).mpr hh.1) hh.2.1)
  obtain ⟨q,hq,hlevel⟩ := parent_distance E r V order (LevelValues.level state) hr hn
    hm.core.core.rooted (LevelValues.shortest E r V order state hm) v hv hh.2.2
  have he : q = p := Option.some.inj (hq.symm.trans hf)
  rw [he] at hlevel
  rw [LevelValues.selected E r V order state hm v hv,hlevel]

theorem stored_root_level (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) : state.values.level r = some 0 := by
  rw [LevelValues.selected E r V order state hm r ((hm.core.core.rooted.2.2.1 r).mp .root),
    LevelValues.root_zero E r V order state hm]

omit [DecidableEq α] in
theorem retained_facts (position : PositionStore.Store α) (T : Nat) (parent : Option α) (p : α)
    (hp : indexedRetain position T parent = some p) :
    parent = some p ∧ PrefixVisited.prefixFlag position T p = true := by
  cases parent with
  | none => simp [indexedRetain] at hp
  | some q =>
    by_cases hf : PrefixVisited.prefixFlag position T q = true
    · have he : q = p := Option.some.inj (by simpa only [indexedRetain,Option.bind_some,ite_eq_left hf] using hp)
      subst p
      exact ⟨rfl,hf⟩
    · simp [indexedRetain,hf] at hp

theorem cut_member (E : α → α → Bool) (r x p : α) (V pre post : List α)
    (state : AuxCore.State α) (parent : Option α) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hp : indexedRetain state.base.core.globalOrder.position (pre.length+1) parent = some p) :
    p ∈ pre ++ [x] := by
  have hold : AuxCore.Model E r V ((pre ++ [x]) ++ post) state := by
    simpa only [List.append_assoc,List.singleton_append] using hm
  have hs := PrefixVisited.prefix_seen state.base.core.globalOrder.position ((pre ++ [x]) ++ post)
    (pre ++ [x]).length hold.core.core.globalOrder.2.1 hold.core.core.rooted.2.1
  have hf : PrefixVisited.prefixFlag state.base.core.globalOrder.position (pre ++ [x]).length p = true := by
    simpa only [List.length_append,List.length_singleton] using (retained_facts _ _ parent p hp).2
  simpa only [List.take_left] using (hs p).mp hf

end DynamicLexBFS.ParentDistanceFacts
