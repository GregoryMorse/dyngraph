module
public import ParentDistanceFacts

@[expose] public section

/-! The initial level invariant for selective resumption. Only vertices
with an exposed first parent must already have their new distance; old
unsettled fields may remain stale until their first resumed hit. -/
namespace DynamicLexBFS.SettledLevels
open Completion ActualDistances HeadFields SelectiveParentView ParentDistanceFacts
variable {α : Type} [DecidableEq α]

def Ready (r : α) (parents : α → Option α) (fields : AuxFields.State α) (d : α → Nat) : Prop :=
  fields.level r = some 0 ∧ ∀ v p, parents v = some p → fields.level v = some (d v)

theorem prefix_levels (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post tail : List α)
    (state : AuxCore.State α) (d : α → Nat) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ tail))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre ++ [x]) ++ tail) d) :
    ∀ v ∈ pre ++ [x], LevelValues.level state v = d v := by
  have hold : AuxCore.Model E r V ((pre ++ [x]) ++ post) state := by
    simpa only [List.append_assoc,List.singleton_append] using hm
  exact PrefixLevels.update_prefix_levels ins E r x y V (pre ++ [x]) post tail hy hr hn
    hold.core.core.rooted ho (LevelValues.level state) d
    (LevelValues.shortest E r V ((pre ++ [x]) ++ post) state hold) hd

theorem insert_ready (E : α → α → Bool) (r x y : α) (V pre post tail : List α)
    (state : AuxCore.State α) (d : α → Nat) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = false) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder (Dynamic.update true E x y) r V ((pre ++ [x]) ++ tail))
    (hd : ShortestOn (Dynamic.update true E x y) r ((pre ++ [x]) ++ tail) d) :
    Ready r (view state.base.core.globalOrder.position (pre.length+1) (HeadFields.insert state x y).1)
      (HeadFields.insert state x y).1 d := by
  have hc := HeadInsert.correct_cost E r x y V pre post state hm hy ha
  have hprefix := prefix_levels true E r x y V pre post tail state d hm hy hr hn ho hd
  have hpos := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  constructor
  · have hry : r ≠ y := by intro he; subst y; exact hy (root_in_cut E r x V pre post hm.core.core.rooted)
    rw [(insert_frame state x y r hry).2,stored_root_level E r V (pre ++ x :: post) state hm]
  · intro v p hv
    have hf := (congrFun hc.1 v).symm.trans hv
    have hdist := prefix_distance (Dynamic.update true E x y) r v p V (pre ++ [x]) tail d hr hn ho hd hf
    have hmem := cut_member E r x p V pre post state ((HeadFields.insert state x y).1.parent v) hm hv
    have hlevel := hprefix p hmem
    have hparent := (retained_facts _ _ ((HeadFields.insert state x y).1.parent v) p hv).1
    by_cases hcut : indexedRetain state.base.core.globalOrder.position (pre.length+1) (state.values.parent y) = none
    · have hout : (HeadFields.insert state x y).1 =
          AuxFields.put state.values y (some x) (some ((state.values.level x).getD 0+1)) := by
        simp only [HeadFields.insert,hpos,Option.getD_some,ite_eq_left hcut]
      by_cases hvy : v = y
      · subst v
        have hxp : x = p := Option.some.inj (by simpa only [hout,AuxFields.put,ite_true] using hparent)
        have hvalue : (HeadFields.insert state x y).1.level y = some (LevelValues.level state x+1) := by
          simp only [hout,AuxFields.put,ite_true,LevelValues.level]
        rw [hvalue,hxp,hlevel,← hdist]
      · have hOldParent := (insert_frame state x y v hvy).1.symm.trans hparent
        have hstored := stored_parent_level E r v p V (pre ++ x :: post) state hm hr hn hOldParent
        rw [(insert_frame state x y v hvy).2,hstored,hlevel,← hdist]
    · have hout : (HeadFields.insert state x y).1 = state.values := by
        simp only [HeadFields.insert,hpos,Option.getD_some,ite_eq_right hcut]
      rw [hout] at hparent
      have hstored := stored_parent_level E r v p V (pre ++ x :: post) state hm hr hn hparent
      rw [hout,hstored,hlevel,← hdist]

theorem delete_ready (E : α → α → Bool) (r x y : α) (V pre post tail : List α)
    (state : AuxCore.State α) (neighbors : List α) (d : α → Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = true) (hr : r ∈ V) (hn : V.Nodup)
    (hpred : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true)
    (ho : RootedOrder (Dynamic.update false E x y) r V ((pre ++ [x]) ++ tail))
    (hd : ShortestOn (Dynamic.update false E x y) r ((pre ++ [x]) ++ tail) d) :
    Ready r (view state.base.core.globalOrder.position (pre.length+1) (delete state x y neighbors).1)
      (delete state x y neighbors).1 d := by
  have hc := HeadDelete.correct_cost E r x y V pre post state neighbors hm hy ha hpred
  have hprefix := prefix_levels false E r x y V pre post tail state d hm hy hr hn ho hd
  have hpos := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  have hlevels := HeadDelete.levels_unchanged E r x y V pre post state neighbors hm hpred
  constructor
  · rw [hlevels,stored_root_level E r V (pre ++ x :: post) state hm]
  · intro v p hv
    have hf := (congrFun hc.1 v).symm.trans hv
    have hdist := prefix_distance (Dynamic.update false E x y) r v p V (pre ++ [x]) tail d hr hn ho hd hf
    have hmem := cut_member E r x p V pre post state ((delete state x y neighbors).1.parent v) hm hv
    have hlevel := hprefix p hmem
    have hparent := (retained_facts _ _ ((delete state x y neighbors).1.parent v) p hv).1
    have hOldParent : state.values.parent v = some p := by
      by_cases hcut : state.values.parent y = some x
      · have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hcut hpred
        have hout : (delete state x y neighbors).1 = putParent state.values y none := by
          simp only [delete,hpos,Option.getD_some,ite_eq_left hcut,hs.1]
        have hvy : v ≠ y := by
          intro he
          subst v
          simp only [hout,putParent,ite_true] at hparent
          cases hparent
        exact (delete_frame state x y v neighbors hvy).1.symm.trans hparent
      · have hout : (delete state x y neighbors).1 = state.values := by simp only [delete,ite_eq_right hcut]
        simpa only [hout] using hparent
    have hstored := stored_parent_level E r v p V (pre ++ x :: post) state hm hr hn hOldParent
    rw [hlevels,hstored,hlevel,← hdist]

end DynamicLexBFS.SettledLevels
