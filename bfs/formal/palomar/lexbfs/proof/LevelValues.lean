module
public import ChildrenUpdate

@[expose] public section

/-! Read the actual maintained levels. Their shortest-distance and ordering
properties are consequences of the state invariant, not caller-supplied
conditions on a separate level sequence. -/
namespace DynamicLexBFS.LevelValues
open Completion Relabel ActualDistances
variable {α : Type} [DecidableEq α]

def level (state : AuxCore.State α) (v : α) : Nat := (state.values.level v).getD 0

theorem shortest (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) : ShortestOn E r order (level state) := by
  obtain ⟨d,hd,hfields⟩ := hm.values
  intro v hv
  have he : level state v = d v := by
    unfold level
    rw [hfields.2 v,ite_eq_left hv]
    rfl
  rw [he]
  exact hd v hv

theorem selected (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (v : α) (hv : v ∈ order) :
    state.values.level v = some (level state v) := by
  obtain ⟨d,_,hfields⟩ := hm.values
  have he : state.values.level v = some (d v) := by simpa only [ite_eq_left hv] using hfields.2 v
  simp only [level,he,Option.getD_some]

theorem monotone (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) :
    ∀ i j, i ≤ j → j < order.length → level state (position order r i) ≤ level state (position order r j) :=
  distance_monotone E r V order (level state) hr hn hm.core.core.rooted (shortest E r V order state hm)

theorem root_zero (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) : level state r = 0 :=
  PrefixLevels.root_zero E r order (level state) ((hm.core.core.rooted.2.2.1 r).mp .root)
    (shortest E r V order state hm)

theorem prefix_le_pivot (E : α → α → Bool) (r pivot : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ pivot :: post) state) (hr : r ∈ V) (hn : V.Nodup) :
    ∀ v ∈ pre, level state v ≤ level state pivot := by
  intro v hv
  obtain ⟨i,hi,hiv⟩ := position_exists pre r v hv
  have hp : position (pre ++ pivot :: post) r i = v :=
    (PrefixLevels.position_append_left pre (pivot :: post) r i hi).trans hiv
  have hh := monotone E r V (pre ++ pivot :: post) state hm hr hn i pre.length (by omega)
    (by simp only [List.length_append,List.length_cons]; omega)
  simpa only [hp,AuxStep.position_pivot pre post r pivot] using hh

theorem retained (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre oldTail newTail : List α)
    (old new : AuxCore.State α) (hold : AuxCore.Model E r V (pre ++ oldTail) old)
    (hnew : AuxCore.Model (Dynamic.update ins E x y) r V (pre ++ newTail) new)
    (hy : y ∉ pre) (hr : r ∈ V) (hn : V.Nodup) :
    ∀ v ∈ pre, level old v = level new v :=
  PrefixLevels.update_prefix_levels ins E r x y V pre oldTail newTail hy hr hn
    hold.core.core.rooted hnew.core.core.rooted (level old) (level new)
    (shortest E r V (pre ++ oldTail) old hold)
    (shortest (Dynamic.update ins E x y) r V (pre ++ newTail) new hnew)

omit [DecidableEq α] in
theorem position_append_right (pre tail : List α) (r : α) (i : Nat) :
    position (pre ++ tail) r (pre.length+i) = position tail r i := by
  simp only [position,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show pre.length ≤ pre.length+i by omega),Nat.add_sub_cancel_left]

theorem pivot_le_tail (E : α → α → Bool) (r pivot : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ pivot :: post) state) (hr : r ∈ V) (hn : V.Nodup) :
    ∀ v ∈ post, level state pivot ≤ level state v := by
  intro v hv
  obtain ⟨j,hj,hjv⟩ := position_exists post r v hv
  have hp : position (pre ++ pivot :: post) r (pre.length+1+j) = v := by
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using
      (position_append_right (pre ++ [pivot]) post r j).trans hjv
  have hh := monotone E r V (pre ++ pivot :: post) state hm hr hn pre.length (pre.length+1+j)
    (by omega) (by simp only [List.length_append,List.length_cons]; omega)
  simpa only [hp,AuxStep.position_pivot pre post r pivot] using hh

end DynamicLexBFS.LevelValues
