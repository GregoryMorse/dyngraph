module
public import TreeLocalCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The independent internal data of a cone, retaining its outgoing root bit.
The outside target is supplied by its parent assembly, not assumed here. -/
structure ConeTreeLocalData {h : V} (tree : RootedParentTree V h) where
  assemblies : ∀ p, FocusAssembly (SiblingVertex tree p)
  escape : V → Prop
  childlessEscape : ∀ x, (∀ c, ¬ TreeChild tree x c) → escape x

def ConeRootBit {h : V} (tree : RootedParentTree V h) :=
  {bit : Bool // (∀ c, ¬ TreeChild tree h c) → bit = true}

noncomputable def coneStripRoot {h : V} {tree : RootedParentTree V h}
    (cone : ConeTreeLocalData tree) : TreeLocalData tree where
  assemblies := cone.assemblies
  escape := fun v => v ≠ h ∧ cone.escape v
  rootEscape := fun selected => selected.1 rfl
  childlessEscape := fun v different childless => ⟨different, cone.childlessEscape v childless⟩

noncomputable def coneRootBit {h : V} {tree : RootedParentTree V h}
    (cone : ConeTreeLocalData tree) : ConeRootBit tree := by
  classical
  exact ⟨decide (cone.escape h), fun childless => by
    simpa only [decide_eq_true_eq] using cone.childlessEscape h childless⟩

noncomputable def coneRestoreRoot {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (bit : ConeRootBit tree) : ConeTreeLocalData tree := by
  classical
  exact {
    assemblies := inputs.assemblies
    escape := fun v => if v = h then bit.val = true else inputs.escape v
    childlessEscape := by
      intro v childless
      by_cases root : v = h
      · subst v
        exact if_pos rfl ▸ bit.property childless
      · exact if_neg root ▸ inputs.childlessEscape v root childless }

theorem cone_tree_local_data_ext {h : V} {tree : RootedParentTree V h}
    {first second : ConeTreeLocalData tree} (assemblies : first.assemblies = second.assemblies)
    (escape : first.escape = second.escape) : first = second := by
  cases first
  cases second
  cases assemblies
  cases escape
  rfl

theorem cone_restore_strip {h : V} {tree : RootedParentTree V h} (cone : ConeTreeLocalData tree) :
    coneRestoreRoot (coneStripRoot cone) (coneRootBit cone) = cone := by
  classical
  apply cone_tree_local_data_ext
  · rfl
  · funext v
    change (if v = h then decide (cone.escape h) = true else v ≠ h ∧ cone.escape v) = cone.escape v
    by_cases root : v = h
    · subst v
      simp
    · simp [root]

theorem cone_strip_restore {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (bit : ConeRootBit tree) :
    coneStripRoot (coneRestoreRoot inputs bit) = inputs := by
  classical
  apply tree_local_data_ext
  · rfl
  · funext v
    change (v ≠ h ∧ (if v = h then bit.val = true else inputs.escape v)) = inputs.escape v
    by_cases root : v = h
    · subst v
      apply propext
      exact ⟨fun selected => False.elim (selected.1 rfl),
        fun selected => False.elim (inputs.rootEscape selected)⟩
    · simp [root]

theorem cone_bit_restore {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (bit : ConeRootBit tree) :
    coneRootBit (coneRestoreRoot inputs bit) = bit := by
  classical
  apply Subtype.ext
  cases value : bit.val <;> simp [coneRootBit, coneRestoreRoot, value]

def ConeRootChoices {h : V} (tree : RootedParentTree V h) := TreeLocalData tree × ConeRootBit tree

noncomputable def coneToRootChoices {h : V} {tree : RootedParentTree V h}
    (cone : ConeTreeLocalData tree) : ConeRootChoices tree := (coneStripRoot cone, coneRootBit cone)

noncomputable def rootChoicesToCone {h : V} {tree : RootedParentTree V h}
    (choices : ConeRootChoices tree) : ConeTreeLocalData tree := coneRestoreRoot choices.fst choices.snd

theorem cone_root_choices_cone {h : V} {tree : RootedParentTree V h} (cone : ConeTreeLocalData tree) :
    rootChoicesToCone (coneToRootChoices cone) = cone := cone_restore_strip cone

theorem root_choices_cone_root_choices {h : V} {tree : RootedParentTree V h}
    (choices : ConeRootChoices tree) : coneToRootChoices (rootChoicesToCone choices) = choices := by
  apply Prod.ext
  · exact cone_strip_restore choices.fst choices.snd
  · exact cone_bit_restore choices.fst choices.snd

theorem tree_root_has_child {h : V} (tree : RootedParentTree V h) (nontrivial : ∃ v, v ≠ h) :
    ∃ c, TreeChild tree h c := by
  classical
  obtain ⟨v, different⟩ := nontrivial
  obtain ⟨a, b, outside, insideVertex, edge, _⟩ := first_entry (S := fun x => x ≠ h) (tree.flow v)
    (show ¬ (h ≠ h) from fun wrong => wrong rfl) different
  have aRoot : a = h := Classical.byContradiction outside
  exact ⟨b, insideVertex, edge.2.symm.trans aRoot⟩

theorem tree_root_childless_iff {h : V} (tree : RootedParentTree V h) :
    (∀ c, ¬ TreeChild tree h c) ↔ ∀ v, v = h := by
  classical
  constructor
  · intro childless v
    apply Classical.byContradiction
    intro different
    obtain ⟨c, child⟩ := tree_root_has_child tree ⟨v, different⟩
    exact childless c child
  · intro singleton c child
    exact child.1 (singleton c)

noncomputable def coneRootBitListing {h : V} (tree : RootedParentTree V h) :
    FiniteListing (ConeRootBit tree) := subtypeListing boolListing _

def freeConeRootBit {h : V} (tree : RootedParentTree V h) (nontrivial : ∃ v, v ≠ h) (bit : Bool) :
    ConeRootBit tree := ⟨bit, fun childless => by
      obtain ⟨c, child⟩ := tree_root_has_child tree nontrivial
      exact False.elim (childless c child)⟩

theorem free_cone_bit_projection {h : V} (tree : RootedParentTree V h)
    (nontrivial : ∃ v, v ≠ h) (bit : ConeRootBit tree) : freeConeRootBit tree nontrivial bit.val = bit := by
  apply Subtype.ext
  rfl

theorem cone_root_bit_count_nontrivial {h : V} (tree : RootedParentTree V h)
    (nontrivial : ∃ v, v ≠ h) : finiteCardinality ⟨coneRootBitListing tree⟩ = 2 := by
  rw [cardinality_bijection ⟨coneRootBitListing tree⟩ ⟨boolListing⟩
    Subtype.val (freeConeRootBit tree nontrivial) (free_cone_bit_projection tree nontrivial) (fun _ => rfl)]
  exact cardinality_from_listing ⟨boolListing⟩ boolListing

def forcedConeRootBit {h : V} (tree : RootedParentTree V h) : ConeRootBit tree := ⟨true, fun _ => rfl⟩

theorem cone_root_bit_count_singleton {h : V} (tree : RootedParentTree V h) (singleton : ∀ v, v = h) :
    finiteCardinality ⟨coneRootBitListing tree⟩ = 1 := by
  have unique : ∀ bit : ConeRootBit tree, forcedConeRootBit tree = bit := by
    intro bit
    apply Subtype.ext
    exact (bit.property ((tree_root_childless_iff tree).mpr singleton)).symm
  rw [cardinality_bijection ⟨coneRootBitListing tree⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => forcedConeRootBit tree) unique (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

end ReducibleFlow.Formal

