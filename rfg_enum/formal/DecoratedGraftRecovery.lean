module
public import CanonicalTreeGraft

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem option_map_project {A B C : Type u} (forward : A → B) (project : B → C)
    (original : A → C) (same : ∀ a, project (forward a) = original a) (value : Option A) :
    Option.map project (Option.map forward value) = Option.map original value := by
  cases value with
  | none => rfl
  | some a => exact congrArg some (same a)

theorem option_map_twice_project {A B C D : Type u} (first : A → B) (second : B → C)
    (project : C → D) (original : A → D)
    (same : ∀ a, project (second (first a)) = original a) (value : Option A) :
    Option.map project (Option.map second (Option.map first value)) = Option.map original value := by
  cases value with
  | none => rfl
  | some a => exact congrArg some (same a)

def originalChildLabel {h p : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (child : SiblingVertex
      (graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree)) p) :
    SiblingVertex tree p :=
  ⟨child.val, child.property.1,
    (graft_canonical_parent listing tree child.val).symm.trans child.property.2⟩

theorem extracted_graft_cell_focus {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) (p : V)
    (child : SiblingVertex
      (graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree)) p) :
    Option.map Subtype.val
      ((graftedCell (extractDecoratedPartition listing inputs) p).val.fst.val child) =
    Option.map Subtype.val ((inputs.assemblies p).val.fst.val (originalChildLabel listing tree child)) := by
  classical
  by_cases root : p = h
  · subst p
    unfold graftedCell
    rw [dif_pos rfl]
    simp only [extractDecoratedPartition,
      transportFocusAssembly, transportForest, transportedFocus, Option.map_map]
    exact option_map_project _ _ _ (fun _ => rfl) _
  · unfold graftedCell
    rw [dif_neg root]
    simp only [extractDecoratedPartition,
      canonicalPartitionCone, transportConeLocals, restrictConeLocals,
      transportFocusAssembly, transportForest, transportedFocus, Option.map_map]
    exact option_map_twice_project _ _ _ _ (fun _ => rfl) _

theorem extracted_graft_cell_direct {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) (p : V)
    (child : SiblingVertex
      (graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree)) p) :
    (graftedCell (extractDecoratedPartition listing inputs) p).val.snd.val child =
      (inputs.assemblies p).val.snd.val (originalChildLabel listing tree child) := by
  classical
  by_cases root : p = h
  · subst p
    unfold graftedCell
    rw [dif_pos rfl]
    simp only [extractDecoratedPartition,
      transportFocusAssembly, transportForestDirect]
    rfl
  · unfold graftedCell
    rw [dif_neg root]
    simp only [extractDecoratedPartition,
      canonicalPartitionCone, transportConeLocals, restrictConeLocals,
      transportFocusAssembly, transportForestDirect]
    rfl

theorem extracted_graft_escape {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    graftedEscape (extractDecoratedPartition listing inputs) = inputs.escape := by
  classical
  funext v
  by_cases root : v = h
  · subst v
    apply propext
    exact ⟨fun escaped => False.elim (grafted_escape_root _ escaped),
      fun escaped => False.elim (inputs.rootEscape escaped)⟩
  · simp only [graftedEscape, dif_neg root, extractDecoratedPartition,
      canonicalPartitionCone, transportConeLocals, restrictConeLocals]
    rfl

/-- The full reconstructed grammar agrees, including all focus, direct,
and cone-root escape bits; tree recovery alone would not establish this. -/
theorem graft_extracted_grammar {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    graftDecoratedGrammar (extractDecoratedPartition listing inputs) = assembleTreeGrammar inputs := by
  classical
  apply flat_grammar_data_ext
  · exact funext (graft_canonical_parent listing tree)
  · funext v
    by_cases root : v = h
    · subst v
      simp [graftDecoratedGrammar, assembleTreeGrammar, assembledFocus]
    · let parent := tree.parent v
      have child : TreeChild
          (graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree))
          parent v := (graft_canonical_tree listing tree).symm ▸ (show TreeChild tree parent v from ⟨root, rfl⟩)
      change assembledFocus (graftDecoratedLocals (extractDecoratedPartition listing inputs)) v =
        assembledFocus inputs v
      rw [assembled_focus_child (graftDecoratedLocals (extractDecoratedPartition listing inputs)) child,
        assembled_focus_child inputs (show TreeChild tree parent v from ⟨root, rfl⟩)]
      exact extracted_graft_cell_focus listing inputs parent ⟨v, child⟩
  · funext v
    by_cases root : v = h
    · subst v
      simp [graftDecoratedGrammar, assembleTreeGrammar, assembledDirect]
    · let parent := tree.parent v
      have child : TreeChild
          (graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree))
          parent v := (graft_canonical_tree listing tree).symm ▸ (show TreeChild tree parent v from ⟨root, rfl⟩)
      change assembledDirect (graftDecoratedLocals (extractDecoratedPartition listing inputs)) v =
        assembledDirect inputs v
      rw [assembled_direct_child (graftDecoratedLocals (extractDecoratedPartition listing inputs)) child,
        assembled_direct_child inputs (show TreeChild tree parent v from ⟨root, rfl⟩)]
      exact extracted_graft_cell_direct listing inputs parent ⟨v, child⟩
  · exact extracted_graft_escape listing inputs

end ReducibleFlow.Formal

