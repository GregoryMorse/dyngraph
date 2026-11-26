module
public import MarkedLevelTreeConjunction

@[expose] public section

/-! The simultaneous level's children are genuine original hierarchy
nodes. Every fat child inside an augmented return state is an old
standalone SCC; the artificial return never creates a fat tree node. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_level_child_original_descent (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    HierarchyDescent state.relation (fun _ => True) state.header
      (fun a => markedLevelLabel state a = q) (markedLevelEntry state q) := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have ne := marked_level_child_entry_different state q different
  have region := marked_level_child_region state q different
  cases hierarchy with
  | node rootIn ambient header headerIn children =>
    let t := markedLevelEntry state q
    have child := children t trivial ne
    have oldEntry := entry_from_child child
    have childEq := child_region_global_scc (t := t) ambient (show True from trivial)
    rw [childEq, ← region] at child oldEntry
    have physicalEntry := (marked_level_entry_spec state q).2.1
    have same : markedLevelEntry state q = header t :=
      common_entry_unique (fun member => different member.symm)
        (marked_level_entry_spec state q).1 (state.strong _ _) physicalEntry oldEntry
    rw [← same] at child
    have childMember : ChildRegion state.relation (fun _ => True) state.header t (markedLevelEntry state q) := by
      rw [childEq, ← region]
      exact (marked_level_entry_spec state q).1
    have childCertificate : EntryHierarchy state.relation
        (ChildRegion state.relation (fun _ => True) state.header t) (markedLevelEntry state q) := by
      rw [childEq, ← region]
      exact child
    have descent : HierarchyDescent state.relation (fun _ => True) state.header
        (ChildRegion state.relation (fun _ => True) state.header t) (markedLevelEntry state q) :=
      .child .self trivial ne childMember childCertificate
    rw [childEq, ← region] at descent
    exact descent

theorem marked_return_level_fat_child_old_scc (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v},
      markedLevelEntry (block.returnState state) q = some d ∧ d ≠ block.entry ∧
        ∀ v, markedLevelLabel (block.returnState state) v = q ↔
          ∃ a : {v // block.region v}, v = some a ∧
            DeletedSCC (inducedRelation state.relation block.region) block.entry d a := by
  let child := block.returnState state
  have region := marked_level_child_region child q different
  have sccFat : ∃ a b, DeletedSCC child.relation child.header (markedLevelEntry child q) a ∧
      DeletedSCC child.relation child.header (markedLevelEntry child q) b ∧ a ≠ b := by
    obtain ⟨a, b, ha, hb, different⟩ := fat.1
    exact ⟨a, b, (Iff.of_eq (congrFun region a)).mp ha,
      (Iff.of_eq (congrFun region b)).mp hb, different⟩
  have absent := marked_return_fat_top_block_excludes_fresh child (markedPeelReturnContext state block)
    (markedLevelEntry child q) sccFat
  have entry := (marked_level_entry_spec child q).1
  cases physical : markedLevelEntry child q with
  | none =>
    have member : DeletedSCC child.relation child.header (markedLevelEntry child q) none := by
      apply (Iff.of_eq (congrFun region none)).mp
      exact physical ▸ entry
    exact False.elim (absent member)
  | some d =>
    refine ⟨d, rfl, ?_, ?_⟩
    · intro same
      have oldNe := marked_level_child_entry_different child q different
      exact oldNe (physical.trans (congrArg some same))
    · intro v
      have original := Iff.of_eq (congrFun region v)
      rw [physical] at original
      exact original.trans (return_deleted_header_old_scc block.entry d v)

end ReducibleFlow.Formal

