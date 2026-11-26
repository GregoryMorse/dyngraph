module
public import LevelListedNamedInputRegistrations

@[expose] public section

/-! Complete named tables preserve all zero/invalid states and sparse key
uniqueness. The generic named total also has its exact native zero branch. -/
namespace ReducibleFlow.Formal

theorem level_root_native_sparse_key_nodup (vertices children marks : Nat) :
    ((levelRootNativeSparseTable vertices children marks).map Prod.fst).Nodup :=
  (level_root_native_table_key_nodup vertices children marks).sublist (List.Sublist.map Prod.fst List.filter_sublist)

theorem level_return_native_sparse_key_nodup (vertices children marks : Nat) :
    ((levelReturnNativeSparseTable vertices children marks).map Prod.fst).Nodup :=
  (level_return_native_table_key_nodup vertices children marks).sublist (List.Sublist.map Prod.fst List.filter_sublist)

theorem level_root_native_sparse_empty (children marks : Nat) : levelRootNativeSparseTable 0 children marks = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨degrees, value⟩ member
  obtain ⟨counted, positive⟩ := (level_root_native_sparse_entry 0 children marks degrees value).mp member
  rw [level_root_native_table_empty] at counted
  exact positive counted

theorem level_root_native_sparse_invalid (vertices children marks : Nat) (outside : vertices - 1 < marks + children) :
    levelRootNativeSparseTable vertices children marks = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨degrees, value⟩ member
  obtain ⟨counted, positive⟩ := (level_root_native_sparse_entry vertices children marks degrees value).mp member
  rw [level_root_native_table_invalid vertices children marks degrees outside] at counted
  exact positive counted

theorem level_return_native_sparse_invalid (vertices children marks : Nat) (outside : vertices < marks + children + 1) :
    levelReturnNativeSparseTable vertices children marks = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨⟨word, returnIn⟩, value⟩ member
  obtain ⟨counted, positive⟩ := (level_return_native_sparse_entry vertices children marks (word, returnIn) value).mp member
  rw [level_return_native_table_invalid vertices children marks word returnIn.val outside] at counted
  exact positive counted

theorem level_refined_native_named_total_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeNamedTotal parentSize mu chi parentReturn = 0 := by
  rw [levelRefinedNativeNamedTotal, levelRefinedNativeNamedTable, List.map_map]
  apply Eq.trans _ (sum_map_zero_weights (levelReturnNativeNamedKeyListing parentSize chi).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_refined_native_named_child_invalid parentSize mu chi parentReturn key.1 key.2.val invalid

theorem level_refined_native_named_totals_equal (parentSize mu chi : Nat) (parentReturn : Bool) :
    levelRefinedNativeNamedTotal parentSize mu chi parentReturn = levelRefinedNativeTotal parentSize mu chi parentReturn := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · exact level_numeric_native_named_totals_equal parentSize mu chi parentReturn guard
  · rw [level_refined_native_named_total_invalid parentSize mu chi parentReturn guard,
      level_refined_native_total_invalid parentSize mu chi parentReturn guard]

end ReducibleFlow.Formal

