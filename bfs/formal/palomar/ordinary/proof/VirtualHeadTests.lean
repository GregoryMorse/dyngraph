module
public import VirtualCompleted

@[expose] public section

/-! The literal raw-parent tests in the two Python head pre-steps agree
with the logical tests on a completed old state. The root's special rank
is one; no missing-parent rank is supplied by the caller. -/
namespace DynamicLexBFS.VirtualHeadTests
variable {α : Type} [DecidableEq α]

def insertTest (r : α) (position : PositionStore.Store α) (T : Nat)
    (tree : VirtualTree.State α) (y : α) : Bool :=
  match tree.parent y with
  | none => true
  | some p => decide (T < if p = r then 1 else (position p).getD 0)

def deleteTest (r : α) (tree : VirtualTree.State α) (x y : α) : Prop :=
  tree.parent y = some x ∨ (x = r ∧ tree.rootEdge y = true)

instance (r : α) (tree : VirtualTree.State α) (x y : α) : Decidable (deleteTest r tree x y) :=
  inferInstanceAs (Decidable (tree.parent y = some x ∨ (x = r ∧ tree.rootEdge y = true)))

theorem root_cut (E : α → α → Bool) (r x : α) (V pre post : List α)
    (state : AuxCore.State α) (hm : AuxCore.Model E r V (pre ++ x :: post) state) :
    PrefixVisited.prefixFlag state.base.core.globalOrder.position (pre.length+1) r = true := by
  have hpositions : PrefixVisited.Positions state.base.core.globalOrder.position ((pre ++ [x]) ++ post) := by
    simpa only [List.append_assoc,List.singleton_append] using hm.core.core.globalOrder.2.1
  have hn : ((pre ++ [x]) ++ post).Nodup := by
    simpa only [List.append_assoc,List.singleton_append] using hm.core.core.rooted.2.1
  have hs := FirstHitCut.initial_seen state.base.core.globalOrder.position (pre ++ [x]) post hpositions hn
  simpa only [List.length_append,List.length_singleton] using
    (hs r).mpr (HeadFields.root_in_cut E r x V pre post hm.core.core.rooted)

theorem insert_iff (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) :
    insertTest r state.base.core.globalOrder.position ((state.base.core.globalOrder.position x).getD 0) tree y = true ↔
      SelectiveParentView.indexedRetain state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0) (state.values.parent y) = none := by
  have hx := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  rw [hx,Option.getD_some]
  cases hp : tree.parent y with
  | none =>
    have hy : state.values.parent y = none := by
      rw [← hf]
      simp [VirtualTree.fields,VirtualTree.parent,hp]
    simp [insertTest,hp,hy,SelectiveParentView.indexedRetain]
  | some p =>
    have hy := (VirtualCompleted.parent_iff E r V (pre ++ x :: post) state tree hm ht hf y p).mp hp
    by_cases hpr : p = r
    · subst p
      have hc := root_cut E r x V pre post state hm
      simp [insertTest,hp,hy,SelectiveParentView.indexedRetain,hc]
    · have hmem := (VirtualCompleted.present_iff E r V (pre ++ x :: post) state tree hm ht hf p).mp
        (ht.parent_present y p hp).2
      have hpos := hm.core.core.globalOrder.2.1 p
      rw [ite_eq_left hmem] at hpos
      simp [insertTest,hp,hpr,hy,SelectiveParentView.indexedRetain,PrefixVisited.prefixFlag,hpos,Nat.not_le]

theorem delete_iff (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α)
    (hm : AuxCore.Model E r V order state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) :
    deleteTest r tree x y ↔ state.values.parent y = some x := by
  have hp := VirtualCompleted.parent_iff E r V order state tree hm ht hf y x
  constructor
  · intro hh
    rcases hh with hraw | ⟨hxr,hroot⟩
    · exact hp.mp hraw
    · apply hp.mp
      rw [hxr]
      exact ht.real_root y hroot
  · intro hh
    exact Or.inl (hp.mpr hh)

end DynamicLexBFS.VirtualHeadTests
