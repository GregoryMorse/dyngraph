module
public import ReturnAttachmentPaths
public import UpChain

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem attach_old_cone_escape_target {E : V → V → Prop} {u h x : V}
    (escapes : ConeEscapeTargets E h) (different : x ≠ h)
    (chain : ∀ p, p ≠ h → Dominates E h p u → escapes.target p = h)
    {a b : Option V} (inside : DominatorCone (attachReturn E u h) (some h) (some x) a)
    (outside : ¬ DominatorCone (attachReturn E u h) (some h) (some x) b)
    (edge : attachReturn E u h a b) : b = some (escapes.target x) := by
  cases a with
  | some a =>
    cases b with
    | some b =>
      have oldInside := attach_old_dominates_iff.mp inside
      have oldOutside : ¬ DominatorCone E h x b := fun member => outside (attach_old_dominates_iff.mpr member)
      exact congrArg some (escapes.unique x different a b oldInside oldOutside edge)
    | none =>
      have sourceEq : a = u := edge
      have newInside : DominatorCone (attachReturn E u h) (some h) (some x) none :=
        attach_new_dominates_iff.mpr (sourceEq ▸ attach_old_dominates_iff.mp inside)
      exact False.elim (outside newInside)
  | none =>
    cases b with
    | none => exact False.elim edge
    | some b =>
      have targetEq := chain x different (attach_new_dominates_iff.mp inside)
      have bh : b = h := edge
      exact congrArg some (bh.trans targetEq.symm)

/-- Attachment is valid precisely when every old cone containing its
attachment point already resolves to the old root. This is an exact
literal-reducibility equivalence on the fresh-vertex construction. -/
theorem attach_return_valid_iff {E : V → V → Prop} {u h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (escapes : ConeEscapeTargets E h) :
    (∀ root, T1T2Collapse (attachReturn E u h) root) ↔
      ∀ x, x ≠ h → Dominates E h x u → escapes.target x = h := by
  let augmentedVertices := attachReturnVertices vertices
  have augmentedComplete := attach_return_vertices_complete vertices complete
  have criterion := flat_sem_iff augmentedVertices augmentedComplete
    (attach_return_strong (u := u) (h := h) strong) (attach_return_flat (u := u) flat)
  constructor
  · intro valid x different ancestor
    have unique := criterion.mp valid
    obtain ⟨a, member, edge⟩ := escapes.carrier x different
    have xNe : (some x : Option V) ≠ some h := fun same => different (Option.some.inj same)
    have oldIn : DominatorCone (attachReturn E u h) (some h) (some x) (some a) :=
      attach_old_dominates_iff.mpr member
    have oldOut : ¬ DominatorCone (attachReturn E u h) (some h) (some x) (some (escapes.target x)) :=
      fun inside => escapes.outside x different (attach_old_dominates_iff.mp inside)
    have newIn : DominatorCone (attachReturn E u h) (some h) (some x) none :=
      attach_new_dominates_iff.mpr ancestor
    have rootOut : ¬ DominatorCone (attachReturn E u h) (some h) (some x) (some h) :=
      fun inside => dominator_cone_excludes_root different (attach_old_dominates_iff.mp inside)
    exact Option.some.inj (unique (some x) xNe (some a) (some (escapes.target x)) none (some h)
      oldIn oldOut newIn rootOut edge rfl)
  · intro chain
    apply criterion.mpr
    intro x different a b c d aIn bOut cIn dOut first second
    cases x with
    | some x =>
      have xNe : x ≠ h := fun same => different (congrArg some same)
      exact (attach_old_cone_escape_target escapes xNe chain aIn bOut first).trans
        (attach_old_cone_escape_target escapes xNe chain cIn dOut second).symm
    | none =>
      have normalize : ∀ p q, DominatorCone (attachReturn E u h) (some h) none p →
          attachReturn E u h p q → q = some h := by
        intro p q member edge
        cases p with
        | some p => exact False.elim (attach_fresh_not_old_dominator (strong h) member)
        | none =>
          cases q with
          | none => exact False.elim edge
          | some q => exact congrArg some edge
      exact (normalize a b aIn first).trans (normalize c d cIn second).symm

theorem attach_at_root_valid {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (escapes : ConeEscapeTargets E h) :
    ∀ root, T1T2Collapse (attachReturn E h h) root := by
  apply (attach_return_valid_iff vertices complete strong flat escapes).mpr
  intro x different member
  exact False.elim (dominator_cone_excludes_root different member)

/-- The resolved-target criterion is exactly the all-UP condition, not
an additional hypothesis about a chosen encoding of the cones. -/
theorem attach_return_all_up_iff {E : V → V → Prop} {u h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    (∀ root, T1T2Collapse (attachReturn E u h) root) ↔
      ∀ x, x ≠ h → Dominates E h x u → coneFocus parents escapes x = none := by
  let data := grammarOfFlatCertificates vertices complete strong flat loopless parents escapes
  let resolved := flatCertificateResolution vertices complete strong flat loopless parents escapes
  have ancestors : ∀ x, TreeCone data.tree x u ↔ Dominates E h x u := by
    intro x
    exact (dominates_iff_parent_reach vertices complete (strong h) parents).symm
  have upEquivalence := resolved_ancestor_targets_h_iff_up_chain data.tree vertices complete
    data.focus data.siblings resolved u
  constructor
  · intro valid x different ancestor
    have targets := (attach_return_valid_iff vertices complete strong flat escapes).mp valid
    have targetChain : ∀ p, TreeCone data.tree p u → p ≠ h → resolved.target p = h :=
      fun p member notRoot => targets p notRoot ((ancestors p).mp member)
    exact upEquivalence.mp targetChain x ((ancestors x).mpr ancestor) different
  · intro allUp
    have chain : AllUpTreeChain data.tree data.focus u :=
      fun x member different => allUp x different ((ancestors x).mp member)
    have targets := upEquivalence.mpr chain
    apply (attach_return_valid_iff vertices complete strong flat escapes).mpr
    intro x different ancestor
    exact targets x ((ancestors x).mpr ancestor) different

/-- The manuscript's return-attachment lemma, including both the root
attachment and the necessary-and-sufficient chain condition at any other
attachment point. Parents and targets are derived from the original flat
instance, and reducibility means literal T1/T2 collapse at every root. -/
theorem return_attachment_characterization {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) :
    (∀ root, T1T2Collapse (attachReturn E h h) root) ∧
      ∀ u, (∀ root, T1T2Collapse (attachReturn E u h) root) ↔
        ∀ x, x ≠ h → Dominates E h x u →
          coneFocus (canonicalDominatorParents vertices complete (strong h))
            (canonicalConeEscapes vertices complete strong flat everywhere) x = none := by
  let parents := canonicalDominatorParents vertices complete (strong h)
  let escapes := canonicalConeEscapes vertices complete strong flat everywhere
  exact ⟨attach_at_root_valid vertices complete strong flat escapes,
    fun _ => attach_return_all_up_iff vertices complete strong flat loopless parents escapes⟩

theorem grammar_return_attachment_iff {h u : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    (∀ root, T1T2Collapse (attachReturn (grammarRelation data resolved) u h) root) ↔
      AllUpTreeChain data.tree data.focus u := by
  have targetEquivalence := attach_return_valid_iff (u := u) vertices complete
    (grammar_strong data vertices complete resolved) (grammar_flat data vertices complete resolved)
    (grammarConeEscapes data vertices complete resolved)
  have upEquivalence := resolved_ancestor_targets_h_iff_up_chain data.tree vertices complete
    data.focus data.siblings resolved u
  constructor
  · intro valid
    apply upEquivalence.mp
    intro p member different
    exact targetEquivalence.mp valid p different
      ((grammar_dominators_exact data vertices complete resolved).mpr member)
  · intro chain
    apply targetEquivalence.mpr
    intro p different dom
    exact upEquivalence.mpr chain p
      ((grammar_dominators_exact data vertices complete resolved).mp dom) different

end ReducibleFlow.Formal

