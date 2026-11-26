module
public import GeneralEntryExitReachableSplit

@[expose] public section

/-! Both full inverses, preserving every original graph edge and every
internal/external lambda coordinate; no subset or label is omitted. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem general_entry_exit_reachable_join_split {h t : V} {selected : V → Prop}
    (entrySelected : selected h) (exitSelected : selected t)
    (graph : GeneralEntryExitReachableFiber h t selected) :
    generalEntryExitReachableJoin (generalEntryExitReachableSplit entrySelected exitSelected graph) = graph := by
  classical
  let original : GeneralRootReachableFiber h selected := ⟨graph.val.val, graph.val.property.1, graph.property⟩
  have same : generalEntryExitRootData (generalEntryExitReachableSplit entrySelected exitSelected graph) =
      generalRootReachableSplit entrySelected original := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · funext pair
      change (if inside : selected pair.val.snd then graph.val.val pair.val.fst pair.val.snd
        else graph.val.val pair.val.fst pair.val.snd) = graph.val.val pair.val.fst pair.val.snd
      split <;> rfl
  apply Subtype.ext
  apply Subtype.ext
  change generalRootReachableJoinEdges (generalEntryExitRootData
    (generalEntryExitReachableSplit entrySelected exitSelected graph)) = graph.val.val
  rw [same]
  exact congrArg Subtype.val (general_root_reachable_join_split entrySelected original)

theorem general_entry_exit_reachable_split_join {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected) :
    generalEntryExitReachableSplit entrySelected exitSelected (generalEntryExitReachableJoin data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext a b
    change generalRootReachableJoinEdges (generalEntryExitRootData data) a.val b.val = data.fst.val a b
    unfold generalRootReachableJoinEdges
    rw [dite_eq_left a.property, dite_eq_left b.property]
    rfl
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext a b
      change generalRootReachableJoinEdges (generalEntryExitRootData data) a.val b.val = data.snd.val.fst.val a b
      unfold generalRootReachableJoinEdges
      rw [dite_eq_right a.property]
      by_cases different : a.val ≠ b.val
      · rw [dite_eq_left different]
        change generalEntryExitFreeBits data ⟨(a.val, b.val), a.property, different⟩ = data.snd.val.fst.val a b
        unfold generalEntryExitFreeBits
        rw [dite_eq_right b.property]
      · rw [dite_eq_right different]
        apply propext
        exact ⟨False.elim, fun edge => data.snd.val.fst.property a
          ((Subtype.ext (Classical.byContradiction different)).symm ▸ edge)⟩
    · funext a pool
      have different : a.val ≠ pool.val := fun same => a.property (same.symm ▸ pool.property)
      change generalRootReachableJoinEdges (generalEntryExitRootData data) a.val pool.val = data.snd.val.snd a pool
      unfold generalRootReachableJoinEdges
      rw [dite_eq_right a.property, dite_eq_left different]
      change generalEntryExitFreeBits data ⟨(a.val, pool.val), a.property, different⟩ = data.snd.val.snd a pool
      unfold generalEntryExitFreeBits
      rw [dite_eq_left pool.property]

end ReducibleFlow.Formal

