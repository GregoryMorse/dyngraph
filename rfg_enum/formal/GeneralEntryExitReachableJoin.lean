module
public import GeneralEntryExitFamilies

@[expose] public section

/-! Actual entry/exit assembly. The existing whole root-reachable edge
producer is reused with the complete reversed pooled complement. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem general_entry_exit_join_selected_edge {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected)
    (a b : {v : V // selected v}) (edge : data.fst.val a b) :
    generalRootReachableJoinEdges (generalEntryExitRootData data) a.val b.val := by
  classical
  unfold generalRootReachableJoinEdges
  rw [dite_eq_left a.property, dite_eq_left b.property]
  exact edge

theorem general_entry_exit_join_complement_edge {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected)
    (a b : {v : V // ¬ selected v}) (edge : data.snd.val.fst.val a b) :
    generalRootReachableJoinEdges (generalEntryExitRootData data) a.val b.val := by
  classical
  have different : a.val ≠ b.val := by
    intro same
    exact data.snd.val.fst.property a ((Subtype.ext same).symm ▸ edge)
  unfold generalRootReachableJoinEdges
  rw [dite_eq_right a.property, dite_eq_left different]
  change generalEntryExitFreeBits data ⟨(a.val, b.val), a.property, different⟩
  unfold generalEntryExitFreeBits
  rw [dite_eq_right b.property]
  exact edge

theorem general_entry_exit_join_cross_edge {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected)
    (a : {v : V // ¬ selected v}) (b : {v : V // selected v}) (edge : data.snd.val.snd a b) :
    generalRootReachableJoinEdges (generalEntryExitRootData data) a.val b.val := by
  classical
  have different : a.val ≠ b.val := fun same => a.property (same.symm ▸ b.property)
  unfold generalRootReachableJoinEdges
  rw [dite_eq_right a.property, dite_eq_left different]
  change generalEntryExitFreeBits data ⟨(a.val, b.val), a.property, different⟩
  unfold generalEntryExitFreeBits
  rw [dite_eq_left b.property]
  exact edge

theorem general_entry_exit_join_coreachable {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected) :
    ∀ v, Reach (generalRootReachableJoinEdges (generalEntryExitRootData data)) v t := by
  classical
  intro v
  have selectedFinish : ∀ start : {v : V // selected v},
      Reach (generalRootReachableJoinEdges (generalEntryExitRootData data)) start.val t := by
    intro start
    exact reach_map Subtype.val (general_entry_exit_join_selected_edge data)
      (data.fst.property.2.2 start)
  by_cases inside : selected v
  · exact selectedFinish ⟨v, inside⟩
  · obtain ⟨last, pool, path, exit⟩ := data.snd.property ⟨v, inside⟩
    exact reach_trans (Reach.tail (reach_map Subtype.val (general_entry_exit_join_complement_edge data) path)
      (general_entry_exit_join_cross_edge data last pool exit)) (selectedFinish pool)

noncomputable def generalEntryExitReachableJoin {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected) :
    GeneralEntryExitReachableFiber h t selected :=
  ⟨⟨generalRootReachableJoinEdges (generalEntryExitRootData data),
    general_root_reachable_join_loopless _, general_entry_exit_join_coreachable data⟩,
      general_root_reachable_join_exact _⟩

end ReducibleFlow.Formal

