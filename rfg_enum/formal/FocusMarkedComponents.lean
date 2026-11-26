module
public import FocusCutAssembly
public import SingleRootFocusTrees

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def focusComponentMembers (vertices : FiniteListing V)
    (forest : RootedFocusForest V) (root : V) (v : V) : Prop :=
  (resolveForestOwners (focusParentForest forest) vertices).owner v = root

theorem focus_component_contains_root (vertices : FiniteListing V)
    (forest : RootedFocusForest V) (root : V) (absent : forest.val root = none) :
    focusComponentMembers vertices forest root root :=
  (resolveForestOwners (focusParentForest forest) vertices).fixed root
    (fun present => present absent)

theorem focus_component_closed (vertices : FiniteListing V)
    (forest : RootedFocusForest V) (root : V) :
    FocusCutClosed forest (focusComponentMembers vertices forest root) := by
  intro a b edge
  let owners := resolveForestOwners (focusParentForest forest) vertices
  have equal : owners.owner b = owners.owner a :=
    forest_owner_path_constant _ owners
      (reach_edge ((focus_parent_arc_iff forest b a).mpr edge))
  exact ⟨fun member => equal.trans member, fun member => equal.symm.trans member⟩

theorem option_subtype_absent_iff {selected : V → Prop} (value : Option {v // selected v}) :
    Option.map Subtype.val value = none ↔ value = none := by
  cases value <;> simp

theorem restricted_focus_absent (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (v : {v // selected v}) :
    (restrictFocusForest forest selected closed).val v = none ↔ forest.val v.val = none := by
  rw [← option_subtype_absent_iff]
  change Option.map Subtype.val (restrictedFocus forest selected closed v) = none ↔ _
  rw [restricted_focus_projection]

theorem focus_component_only_root (vertices : FiniteListing V)
    (forest : RootedFocusForest V) (root : V) (absent : forest.val root = none) :
    FocusOnlyRoot
      (restrictFocusForest forest (focusComponentMembers vertices forest root)
        (focus_component_closed vertices forest root))
      ⟨root, focus_component_contains_root vertices forest root absent⟩ := by
  constructor
  · exact (restricted_focus_absent _ _ _ _).mpr absent
  · intro v localAbsent
    have atRoot := (restricted_focus_absent _ _ _ v).mp localAbsent
    let owners := resolveForestOwners (focusParentForest forest) vertices
    have fixed : owners.owner v.val = v.val := owners.fixed v.val (fun present => present atRoot)
    exact Subtype.ext (fixed.symm.trans v.property)

theorem only_root_focus_path (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (root : V) (onlyRoot : FocusOnlyRoot forest root) (v : V) :
    Reach (ForestArc forest) v root := by
  let owners := resolveForestOwners (focusParentForest forest) vertices
  have same : owners.owner v = root :=
    onlyRoot.2 _ (Classical.byContradiction (owners.root v))
  have path := forest_owner_path (focusParentForest forest) vertices owners v
  rw [same] at path
  exact reach_mono (fun a b edge => (focus_parent_arc_iff forest b a).mp edge)
    (reach_reverse path)

theorem focus_component_iff_root_path (vertices : FiniteListing V)
    (forest : RootedFocusForest V) (root : V) (absent : forest.val root = none) (v : V) :
    focusComponentMembers vertices forest root v ↔ Reach (ForestArc forest) v root := by
  let owners := resolveForestOwners (focusParentForest forest) vertices
  constructor
  · intro member
    have path := forest_owner_path (focusParentForest forest) vertices owners v
    change owners.owner v = root at member
    rw [member] at path
    exact reach_mono (fun a b edge => (focus_parent_arc_iff forest b a).mp edge)
      (reach_reverse path)
  · intro path
    have same := forest_owner_path_constant (focusParentForest forest) owners
      (reach_mono (fun a b edge => (focus_parent_arc_iff forest a b).mpr edge) (reach_reverse path))
    change owners.owner v = root
    exact same.symm.trans (owners.fixed root (fun present => present absent))

abbrev RootMarkedFocusAssembly (V : Type u) :=
  {pair : FocusAssembly V × V // pair.fst.val.fst.val pair.snd = none}

abbrev OnlyRootFocusAssembly (V : Type u) (root : V) :=
  {assembly : FocusAssembly V // FocusOnlyRoot assembly.val.fst root}

abbrev RootComponentSelection (V : Type u) :=
  Sigma (fun selected : V → Prop =>
    (Sigma (fun root : {v // selected v} => OnlyRootFocusAssembly {v // selected v} root)) ×
      FocusAssembly {v // ¬ selected v})

noncomputable def extractMarkedFocusComponent (vertices : FiniteListing V)
    (data : RootMarkedFocusAssembly V) : RootComponentSelection V :=
  let selected := focusComponentMembers vertices data.val.fst.val.fst data.val.snd
  let closed := focus_component_closed vertices data.val.fst.val.fst data.val.snd
  let root : {v // selected v} :=
    ⟨data.val.snd, focus_component_contains_root vertices _ _ data.property⟩
  ⟨selected,
    (⟨root, ⟨restrictFocusAssembly vertices data.val.fst selected closed,
      focus_component_only_root vertices _ _ data.property⟩⟩,
    restrictFocusAssembly vertices data.val.fst (fun v => ¬ selected v)
      (focus_cut_complement _ _ closed))⟩

theorem joined_component_root_absent (selected : V → Prop)
    (inside : Sigma (fun root : {v // selected v} => OnlyRootFocusAssembly {v // selected v} root))
    (outside : FocusAssembly {v // ¬ selected v}) :
    joinedCutFocus selected inside.snd.val.val.fst outside.val.fst inside.fst.val = none := by
  rw [joined_cut_focus_inside]
  exact (option_subtype_absent_iff _).mpr inside.snd.property.1

noncomputable def joinMarkedFocusComponent (vertices : FiniteListing V)
    (data : RootComponentSelection V) : RootMarkedFocusAssembly V :=
  ⟨(joinFocusAssembly vertices data.fst data.snd.fst.snd.val data.snd.snd, data.snd.fst.fst.val),
    joined_component_root_absent data.fst data.snd.fst data.snd.snd⟩

theorem joined_marked_component_members (vertices : FiniteListing V) (selected : V → Prop)
    (inside : Sigma (fun root : {v // selected v} => OnlyRootFocusAssembly {v // selected v} root))
    (outside : FocusAssembly {v // ¬ selected v}) :
    focusComponentMembers vertices
      (joinFocusForest selected inside.snd.val.val.fst outside.val.fst) inside.fst.val = selected := by
  funext v
  apply propext
  rw [focus_component_iff_root_path vertices _ _ (joined_component_root_absent selected inside outside)]
  constructor
  · intro path
    exact (focus_cut_path _ selected (join_focus_cut_closed _ _ _) path).mpr inside.fst.property
  · intro member
    have path := only_root_focus_path (subtypeListing vertices selected)
      inside.snd.val.val.fst inside.fst inside.snd.property ⟨v, member⟩
    exact reach_map Subtype.val
      (fun a b edge => (joined_cut_arc_inside selected inside.snd.val.val.fst outside.val.fst a b).mpr edge)
      path

theorem marked_component_join_extract (vertices : FiniteListing V)
    (data : RootMarkedFocusAssembly V) :
    joinMarkedFocusComponent vertices (extractMarkedFocusComponent vertices data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · exact joined_restricted_assembly vertices _ _ _
  · rfl

theorem pointed_only_root_assembly_ext (first second : Sigma (fun root : V => OnlyRootFocusAssembly V root))
    (same : first.snd.val = second.snd.val) : first = second := by
  have roots : first.fst = second.fst :=
    (first.snd.property.2 second.fst (same ▸ second.snd.property.1)).symm
  rcases first with ⟨firstRoot, first⟩
  rcases second with ⟨secondRoot, second⟩
  cases roots
  exact congrArg (Sigma.mk firstRoot) (Subtype.ext same)

/-- The inverse is stated for an arbitrary equal cut first. This avoids
assuming a supplied component partition in the actual extraction map. -/
theorem marked_component_extract_equal_cut (vertices : FiniteListing V)
    (selected recovered : V → Prop)
    (inside : Sigma (fun root : {v // selected v} => OnlyRootFocusAssembly {v // selected v} root))
    (outside : FocusAssembly {v // ¬ selected v}) (same : recovered = selected)
    (closed : FocusCutClosed (joinFocusForest selected inside.snd.val.val.fst outside.val.fst) recovered)
    (root : {v // recovered v})
    (onlyRoot : FocusOnlyRoot
      (restrictFocusForest (joinFocusForest selected inside.snd.val.val.fst outside.val.fst) recovered closed) root) :
    (⟨recovered,
      (⟨root, ⟨restrictFocusAssembly vertices
        (joinFocusAssembly vertices selected inside.snd.val outside) recovered closed, onlyRoot⟩⟩,
       restrictFocusAssembly vertices (joinFocusAssembly vertices selected inside.snd.val outside)
         (fun v => ¬ recovered v) (focus_cut_complement _ _ closed))⟩ : RootComponentSelection V) =
      ⟨selected, (inside, outside)⟩ := by
  cases same
  apply congrArg (Sigma.mk selected)
  apply Prod.ext
  · apply pointed_only_root_assembly_ext
    exact restricted_join_assembly_inside vertices selected inside.snd.val outside
  · exact restricted_join_assembly_outside vertices selected inside.snd.val outside

theorem marked_component_extract_join (vertices : FiniteListing V)
    (data : RootComponentSelection V) :
    extractMarkedFocusComponent vertices (joinMarkedFocusComponent vertices data) = data := by
  rcases data with ⟨selected, inside, outside⟩
  exact marked_component_extract_equal_cut vertices selected _ inside outside
    (joined_marked_component_members vertices selected inside outside) _ _ _

noncomputable def markedFocusComponentLabels (vertices : FiniteListing V) :
    LabelIso (RootMarkedFocusAssembly V) (RootComponentSelection V) :=
  ⟨extractMarkedFocusComponent vertices, joinMarkedFocusComponent vertices,
    marked_component_join_extract vertices, marked_component_extract_join vertices⟩

end ReducibleFlow.Formal

