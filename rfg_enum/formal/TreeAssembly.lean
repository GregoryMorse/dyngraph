module
public import SiblingAssembly
public import FlatGrammarBijection

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Independent local assemblies and escape bits on a fixed parent tree. -/
structure TreeLocalData {h : V} (tree : RootedParentTree V h) where
  assemblies : ∀ p, FocusAssembly (SiblingVertex tree p)
  escape : V → Prop
  rootEscape : ¬ escape h
  childlessEscape : ∀ x, x ≠ h → (∀ c, ¬ TreeChild tree x c) → escape x

noncomputable def assembledFocus {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (v : V) : Option V := by
  classical
  exact if root : v = h then none else
    Option.map Subtype.val ((inputs.assemblies (tree.parent v)).val.fst.val ⟨v, root, rfl⟩)

noncomputable def assembledDirect {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (v : V) : Prop := by
  classical
  exact if root : v = h then False else
    (inputs.assemblies (tree.parent v)).val.snd.val ⟨v, root, rfl⟩

theorem assembled_focus_child {h p c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (child : TreeChild tree p c) :
    assembledFocus inputs c =
      Option.map Subtype.val ((inputs.assemblies p).val.fst.val ⟨c, child⟩) := by
  classical
  obtain ⟨notRoot, parent⟩ := child
  subst p
  simp only [assembledFocus, dif_neg notRoot]

theorem assembled_direct_child {h p c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (child : TreeChild tree p c) :
    assembledDirect inputs c = (inputs.assemblies p).val.snd.val ⟨c, child⟩ := by
  classical
  obtain ⟨notRoot, parent⟩ := child
  subst p
  simp only [assembledDirect, dif_neg notRoot]

theorem option_subtype_some_iff {P : V → Prop} (value : Option {v // P v}) (b : {v // P v}) :
    Option.map Subtype.val value = some b.val ↔ value = some b := by
  cases value with
  | none => simp [Option.map]
  | some a =>
    change some a.val = some b.val ↔ some a = some b
    exact ⟨fun same => congrArg some (Subtype.ext (Option.some.inj same)),
      fun same => congrArg some (congrArg Subtype.val (Option.some.inj same))⟩

theorem option_subtype_map_injective {P : V → Prop} (first second : Option {v // P v})
    (same : Option.map Subtype.val first = Option.map Subtype.val second) : first = second := by
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some b => cases same
  | some a =>
    cases second with
    | none => cases same
    | some b => exact congrArg some (Subtype.ext (Option.some.inj same))

theorem assembled_focus_local_iff {h p : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (a b : SiblingVertex tree p) :
    assembledFocus inputs a.val = some b.val ↔
      ForestArc (inputs.assemblies p).val.fst a b := by
  rw [assembled_focus_child inputs a.property]
  exact option_subtype_some_iff _ b

theorem assembled_focus_siblings {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) : SiblingFocus tree (assembledFocus inputs) := by
  classical
  intro a b notRoot edge
  let label : SiblingVertex tree (tree.parent a) := ⟨a, notRoot, rfl⟩
  have projected : Option.map Subtype.val
      ((inputs.assemblies (tree.parent a)).val.fst.val label) = some b := by
    simpa only [assembledFocus, dif_neg notRoot] using edge
  cases focused : (inputs.assemblies (tree.parent a)).val.fst.val label with
  | none => rw [focused] at projected; cases projected
  | some target =>
    rw [focused] at projected
    have targetEq : target.val = b := Option.some.inj projected
    refine ⟨targetEq ▸ target.property, ?_⟩
    intro same
    have labelEq : target = label := Subtype.ext (targetEq.trans same)
    exact forest_no_self_focus (inputs.assemblies (tree.parent a)).val.fst label
      (focused.trans (congrArg some labelEq))

theorem assembled_focus_acyclic {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) : Acyclic (GrammarFocusArc (h := h) (assembledFocus inputs)) := by
  intro a b edge back
  let p := tree.parent a
  have aChild : TreeChild tree p a := ⟨edge.1, rfl⟩
  have bChild : TreeChild tree p b := (assembled_focus_siblings inputs a b edge.1 edge.2).1
  have level := (sibling_focus_reach_level tree (assembledFocus inputs)
    (assembled_focus_siblings inputs) bChild back).2
  have lifted : Reach (ForestArc (inputs.assemblies p).val.fst) ⟨b, bChild⟩ ⟨a, aChild⟩ :=
    reach_subtype_relation bChild aChild (reach_mono (fun x y localEdge =>
      ⟨localEdge.1, localEdge.2.1,
        (assembled_focus_local_iff inputs ⟨x, localEdge.1⟩ ⟨y, localEdge.2.1⟩).mp
          localEdge.2.2.2⟩) level)
  exact (inputs.assemblies p).val.fst.property ⟨a, aChild⟩ ⟨b, bChild⟩
    ((assembled_focus_local_iff inputs ⟨a, aChild⟩ ⟨b, bChild⟩).mp edge.2) lifted

theorem assembled_direct_or_two {h p c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (child : TreeChild tree p c) :
    assembledDirect inputs c ∨ ∃ d e, TreeChild tree p d ∧ TreeChild tree p e ∧ d ≠ e ∧
      assembledFocus inputs d = some c ∧ assembledFocus inputs e = some c := by
  rcases (inputs.assemblies p).val.snd.property ⟨c, child⟩ with direct | branch
  · exact Or.inl ((assembled_direct_child inputs child).symm ▸ direct)
  · obtain ⟨d, e, distinct, first, second⟩ := branch
    exact Or.inr ⟨d.val, e.val, d.property, e.property,
      (fun same => distinct (Subtype.ext same)),
      (assembled_focus_local_iff inputs d ⟨c, child⟩).mpr first,
      (assembled_focus_local_iff inputs e ⟨c, child⟩).mpr second⟩

theorem assembled_direct_reach {h p c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (child : TreeChild tree p c) :
    ∃ d, TreeChild tree p d ∧ assembledDirect inputs d ∧
      Reach (GrammarFocusArc (h := h) (assembledFocus inputs)) d c := by
  obtain ⟨d, direct, path⟩ := (inputs.assemblies p).property ⟨c, child⟩
  exact ⟨d.val, d.property, (assembled_direct_child inputs d.property).symm ▸ direct,
    reach_map Subtype.val (fun a b edge =>
      ⟨a.property.1, (assembled_focus_local_iff inputs a b).mpr edge⟩) path⟩

/-- Every independent collection of local counted objects reconstructs a
valid grammar; no further inter-level focus or direct-set condition is hidden. -/
noncomputable def assembleTreeGrammar {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) : FlatGrammarData V h := by
  classical
  exact {
    tree := tree
    focus := assembledFocus inputs
    rootFocus := by simp [assembledFocus]
    siblings := assembled_focus_siblings inputs
    acyclicFocus := assembled_focus_acyclic inputs
    direct := assembledDirect inputs
    rootDirect := by simp [assembledDirect]
    directOrTwo := fun _ _ child => assembled_direct_or_two inputs child
    directReach := fun _ _ child => assembled_direct_reach inputs child
    escape := inputs.escape
    rootEscape := inputs.rootEscape
    childlessEscape := inputs.childlessEscape }

noncomputable def extractTreeLocals {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) : TreeLocalData data.tree where
  assemblies := grammarSiblingAssembly listing data
  escape := data.escape
  rootEscape := data.rootEscape
  childlessEscape := data.childlessEscape

theorem assemble_extract_tree_locals {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) :
    assembleTreeGrammar (extractTreeLocals listing data) = data := by
  classical
  apply flat_grammar_data_ext
  · rfl
  · funext v
    by_cases root : v = h
    · subst v
      change assembledFocus (extractTreeLocals listing data) h = data.focus h
      rw [data.rootFocus]
      simp [assembledFocus]
    · change assembledFocus (extractTreeLocals listing data) v = data.focus v
      rw [assembled_focus_child _ (show TreeChild data.tree (data.tree.parent v) v from ⟨root, rfl⟩)]
      exact sibling_focus_project data (data.tree.parent v) ⟨v, root, rfl⟩
  · funext v
    by_cases root : v = h
    · subst v
      apply propext
      exact ⟨fun direct => False.elim (by simp [assembleTreeGrammar, assembledDirect] at direct),
        fun direct => False.elim (data.rootDirect direct)⟩
    · exact assembled_direct_child _ ⟨root, rfl⟩
  · rfl

theorem tree_local_data_ext {h : V} {tree : RootedParentTree V h} {first second : TreeLocalData tree}
    (assemblies : first.assemblies = second.assemblies) (escape : first.escape = second.escape) :
    first = second := by
  cases first
  cases second
  cases assemblies
  cases escape
  rfl

theorem extract_assemble_tree_locals {h : V} {tree : RootedParentTree V h}
    (listing : FiniteListing V) (inputs : TreeLocalData tree) :
    extractTreeLocals listing (assembleTreeGrammar inputs) = inputs := by
  classical
  apply tree_local_data_ext
  · funext p
    apply Subtype.ext
    have forestEq : (siblingForest (assembleTreeGrammar inputs) p) =
        (inputs.assemblies p).val.fst := by
      apply Subtype.ext
      funext a
      have projected := sibling_focus_project (assembleTreeGrammar inputs) p a
      change Option.map Subtype.val (siblingFocus (assembleTreeGrammar inputs) p a) =
        assembledFocus inputs a.val at projected
      rw [assembled_focus_child inputs a.property] at projected
      change Option.map Subtype.val (siblingFocus (assembleTreeGrammar inputs) p a) =
        Option.map Subtype.val ((inputs.assemblies p).val.fst.val a) at projected
      exact option_subtype_map_injective _ _ projected
    change Sigma.mk (siblingForest (assembleTreeGrammar inputs) p)
      (siblingDirect (assembleTreeGrammar inputs) p) = (inputs.assemblies p).val
    cases pairEq : (inputs.assemblies p).val with
    | mk forest direct =>
      rw [pairEq] at forestEq
      cases forestEq
      have directEq : siblingDirect (assembleTreeGrammar inputs) p = direct := by
        apply Subtype.ext
        funext c
        have pointwise := assembled_direct_child inputs c.property
        rw [pairEq] at pointwise
        exact pointwise
      rw [directEq]
      rfl
  · rfl

end ReducibleFlow.Formal

