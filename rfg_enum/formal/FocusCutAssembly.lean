module
public import FocusCutDecomposition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def joinedCutDirect (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) (v : V) : Prop := by
  classical
  exact if member : selected v then inside.val.snd.val ⟨v, member⟩
    else outside.val.snd.val ⟨v, member⟩

theorem joined_cut_direct_inside (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) (v : {v // selected v}) :
    joinedCutDirect selected inside outside v.val = inside.val.snd.val v := by
  simp [joinedCutDirect, v.property]

theorem joined_cut_direct_outside (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) (v : {v // ¬ selected v}) :
    joinedCutDirect selected inside outside v.val = outside.val.snd.val v := by
  simp [joinedCutDirect, v.property]

noncomputable def joinFocusDirect (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) :
    ForestDirectSet (joinFocusForest selected inside.val.fst outside.val.fst) := by
  classical
  refine ⟨joinedCutDirect selected inside outside, ?_⟩
  intro v
  by_cases member : selected v
  · rcases inside.val.snd.property ⟨v, member⟩ with direct | branch
    · exact Or.inl ((joined_cut_direct_inside selected inside outside ⟨v, member⟩).symm ▸ direct)
    · obtain ⟨d, e, distinct, first, second⟩ := branch
      exact Or.inr ⟨d.val, e.val, (fun same => distinct (Subtype.ext same)),
        (joined_cut_arc_inside selected inside.val.fst outside.val.fst d ⟨v, member⟩).mpr first,
        (joined_cut_arc_inside selected inside.val.fst outside.val.fst e ⟨v, member⟩).mpr second⟩
  · rcases outside.val.snd.property ⟨v, member⟩ with direct | branch
    · exact Or.inl ((joined_cut_direct_outside selected inside outside ⟨v, member⟩).symm ▸ direct)
    · obtain ⟨d, e, distinct, first, second⟩ := branch
      exact Or.inr ⟨d.val, e.val, (fun same => distinct (Subtype.ext same)),
        (joined_cut_arc_outside selected inside.val.fst outside.val.fst d ⟨v, member⟩).mpr first,
        (joined_cut_arc_outside selected inside.val.fst outside.val.fst e ⟨v, member⟩).mpr second⟩

noncomputable def joinFocusAssembly (vertices : FiniteListing V) (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) : FocusAssembly V :=
  focusAssemblyFromPair vertices
    ⟨joinFocusForest selected inside.val.fst outside.val.fst, joinFocusDirect selected inside outside⟩

theorem restricted_join_focus_inside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) :
    restrictFocusForest (joinFocusForest selected inside outside) selected
      (join_focus_cut_closed selected inside outside) = inside := by
  apply Subtype.ext
  funext v
  apply option_subtype_map_injective
  exact (restricted_focus_projection _ _ (join_focus_cut_closed selected inside outside) v).trans
    (joined_cut_focus_inside selected inside outside v)

theorem restricted_join_focus_outside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) :
    restrictFocusForest (joinFocusForest selected inside outside) (fun v => ¬ selected v)
      (focus_cut_complement _ _ (join_focus_cut_closed selected inside outside)) = outside := by
  apply Subtype.ext
  funext v
  apply option_subtype_map_injective
  exact (restricted_focus_projection _ _
    (focus_cut_complement _ _ (join_focus_cut_closed selected inside outside)) v).trans
    (joined_cut_focus_outside selected inside outside v)

theorem joined_restricted_focus (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) :
    joinFocusForest selected (restrictFocusForest forest selected closed)
      (restrictFocusForest forest (fun v => ¬ selected v) (focus_cut_complement forest selected closed)) =
      forest := by
  classical
  apply Subtype.ext
  funext v
  by_cases member : selected v
  · exact (joined_cut_focus_inside _ _ _ ⟨v, member⟩).trans
      (restricted_focus_projection _ _ closed _)
  · exact (joined_cut_focus_outside _ _ _ ⟨v, member⟩).trans
      (restricted_focus_projection _ _ (focus_cut_complement forest selected closed) _)

theorem restricted_join_assembly_inside (vertices : FiniteListing V) (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) :
    restrictFocusAssembly vertices (joinFocusAssembly vertices selected inside outside) selected
      (join_focus_cut_closed selected inside.val.fst outside.val.fst) = inside := by
  apply focus_assembly_ext
  · exact congrArg Subtype.val (restricted_join_focus_inside selected inside.val.fst outside.val.fst)
  · funext v
    exact joined_cut_direct_inside selected inside outside v

theorem restricted_join_assembly_outside (vertices : FiniteListing V) (selected : V → Prop)
    (inside : FocusAssembly {v // selected v})
    (outside : FocusAssembly {v // ¬ selected v}) :
    restrictFocusAssembly vertices (joinFocusAssembly vertices selected inside outside) (fun v => ¬ selected v)
      (focus_cut_complement _ _ (join_focus_cut_closed selected inside.val.fst outside.val.fst)) = outside := by
  apply focus_assembly_ext
  · exact congrArg Subtype.val (restricted_join_focus_outside selected inside.val.fst outside.val.fst)
  · funext v
    exact joined_cut_direct_outside selected inside outside v

theorem joined_restricted_assembly (vertices : FiniteListing V) (selected : V → Prop)
    (assembly : FocusAssembly V) (closed : FocusCutClosed assembly.val.fst selected) :
    joinFocusAssembly vertices selected (restrictFocusAssembly vertices assembly selected closed)
      (restrictFocusAssembly vertices assembly (fun v => ¬ selected v)
        (focus_cut_complement assembly.val.fst selected closed)) = assembly := by
  classical
  apply focus_assembly_ext
  · exact congrArg Subtype.val (joined_restricted_focus assembly.val.fst selected closed)
  · funext v
    by_cases member : selected v
    · exact joined_cut_direct_inside _ _ _ ⟨v, member⟩
    · exact joined_cut_direct_outside _ _ _ ⟨v, member⟩

abbrev CutFocusAssemblies (V : Type u) (selected : V → Prop) :=
  {assembly : FocusAssembly V // FocusCutClosed assembly.val.fst selected}

noncomputable def focusCutAssemblyLabels (vertices : FiniteListing V) (selected : V → Prop) :
    LabelIso (CutFocusAssemblies V selected)
      (FocusAssembly {v // selected v} × FocusAssembly {v // ¬ selected v}) where
  forward data :=
    (restrictFocusAssembly vertices data.val selected data.property,
     restrictFocusAssembly vertices data.val (fun v => ¬ selected v)
       (focus_cut_complement data.val.val.fst selected data.property))
  backward data := ⟨joinFocusAssembly vertices selected data.fst data.snd,
    join_focus_cut_closed selected data.fst.val.fst data.snd.val.fst⟩
  left_inverse data := Subtype.ext (joined_restricted_assembly vertices selected data.val data.property)
  right_inverse data := Prod.ext
    (restricted_join_assembly_inside vertices selected data.fst data.snd)
    (restricted_join_assembly_outside vertices selected data.fst data.snd)

noncomputable def cutFocusAssemblyListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (CutFocusAssemblies V selected) :=
  subtypeListing (focusAssemblyListing vertices) _

theorem focus_cut_assembly_count (vertices : FiniteListing V) (selected : V → Prop) :
    finiteCardinality ⟨cutFocusAssemblyListing vertices selected⟩ =
      finiteCardinality ⟨focusAssemblyListing (subtypeListing vertices selected)⟩ *
        finiteCardinality ⟨focusAssemblyListing (subtypeListing vertices (fun v => ¬ selected v))⟩ := by
  let inside := focusAssemblyListing (subtypeListing vertices selected)
  let outside := focusAssemblyListing (subtypeListing vertices (fun v => ¬ selected v))
  let labels := focusCutAssemblyLabels vertices selected
  rw [cardinality_bijection _ ⟨productListing inside outside⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse]
  exact cardinality_product ⟨inside⟩ ⟨outside⟩ _

end ReducibleFlow.Formal

