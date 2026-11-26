module
public import GrammarRecovery
public import FlatDecomposition

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Extraction from any valid flat graph, with its derived parent and
escape certificates supplied explicitly so the inverse proof can compare
them with the certificates derived from the independent constructor. -/
noncomputable def grammarOfFlatCertificates {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) : FlatGrammarData V h := by
  classical
  let tree : RootedParentTree V h :=
    ⟨parents.parent, parents.root, parent_arcs_acyclic (strong h) parents,
      parent_tree_flow vertices complete (strong h) parents⟩
  refine {
    tree := tree
    focus := coneFocus parents escapes
    rootFocus := ?_
    siblings := ?_
    acyclicFocus := focus_arcs_acyclic strong flat parents escapes
    direct := fun v => E (parents.parent v) v
    rootDirect := ?_
    directOrTwo := ?_
    directReach := ?_
    escape := fun v => E v (escapes.target v)
    rootEscape := ?_
    childlessEscape := ?_
  }
  · simp only [coneFocus, escapes.root, true_or, if_true]
  · intro x y different focused
    exact focus_is_sibling vertices complete strong flat parents escapes different focused
  · rw [parents.root]
    exact loopless h
  · intro p c child
    rcases direct_or_two_foci vertices complete (strong h) parents escapes child with direct | two
    · apply Or.inl
      change E (parents.parent c) c
      have parentEq : parents.parent c = p := child.2
      rw [parentEq]
      exact direct
    · exact Or.inr two
  · intro p c child
    obtain ⟨d, dChild, direct, path⟩ := direct_focus_reachable vertices complete strong parents escapes child
    exact ⟨d, dChild, by simpa only [dChild.2] using direct, path⟩
  · rw [escapes.root]
    exact loopless h
  · intro x different childless
    exact childless_escape_bit_forced strong flat parents escapes different childless

def flatCertificateResolution {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    ResolvedTreeFocus (grammarOfFlatCertificates vertices complete strong flat loopless parents escapes).tree
      (grammarOfFlatCertificates vertices complete strong flat loopless parents escapes).focus where
  target := escapes.target
  root := escapes.root
  some := fun _ _ _ focused => (focus_some_iff parents escapes).mp focused |>.1
  up := fun _ different focused => focus_up_resolves parents escapes different focused

theorem flat_certificate_reconstruction {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    grammarRelation (grammarOfFlatCertificates vertices complete strong flat loopless parents escapes)
      (flatCertificateResolution vertices complete strong flat loopless parents escapes) = E := by
  funext a b
  apply propext
  change ((DominatorChild parents a b ∧ E (parents.parent b) b) ∨
    (a ≠ h ∧ E a (escapes.target a) ∧ b = escapes.target a)) ↔ E a b
  refine Iff.trans ?_ (flat_edge_reconstruction (strong h) flat loopless parents escapes).symm
  constructor
  · intro encoded
    rcases encoded with ⟨child, edge⟩ | escape
    · exact Or.inl ⟨child, by simpa only [child.2] using edge⟩
    · exact Or.inr escape
  · intro encoded
    rcases encoded with ⟨child, edge⟩ | escape
    · exact Or.inl ⟨child, by simpa only [child.2] using edge⟩
    · exact Or.inr escape

noncomputable def extractFlatGrammar {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) : FlatGrammarData V h :=
  grammarOfFlatCertificates vertices complete strong flat loopless
    (canonicalDominatorParents vertices complete (strong h))
    (canonicalConeEscapes vertices complete strong flat everywhere)

noncomputable def compileFlatGrammar {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) : V → V → Prop :=
  grammarRelation data (resolveTreeFocus data.tree vertices complete data.focus)

theorem compile_extract_flat_grammar {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) :
    compileFlatGrammar (extractFlatGrammar vertices complete strong flat loopless everywhere) vertices complete = E := by
  let parents := canonicalDominatorParents vertices complete (strong h)
  let escapes := canonicalConeEscapes vertices complete strong flat everywhere
  let data := grammarOfFlatCertificates vertices complete strong flat loopless parents escapes
  let resolved := flatCertificateResolution vertices complete strong flat loopless parents escapes
  exact (grammar_resolution_independent data vertices complete
    (resolveTreeFocus data.tree vertices complete data.focus) resolved).trans
    (flat_certificate_reconstruction vertices complete strong flat loopless parents escapes)

theorem flat_certificate_data_recovery {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    grammarOfFlatCertificates vertices complete (grammar_strong data vertices complete resolved)
      (grammar_flat data vertices complete resolved) (fun _ => grammar_loopless data vertices complete resolved)
      (grammarDominatorParents data vertices complete resolved)
      (grammarConeEscapes data vertices complete resolved) = data := by
  apply flat_grammar_data_ext
  · rfl
  · funext x
    exact grammar_focus_recovery data vertices complete resolved
  · funext v
    apply propext
    change grammarRelation data resolved (data.tree.parent v) v ↔ data.direct v
    by_cases root : v = h
    · subst v
      rw [data.tree.root]
      exact ⟨fun edge => False.elim (grammar_loopless data vertices complete resolved edge),
        fun direct => False.elim (data.rootDirect direct)⟩
    · exact grammar_direct_recovery data vertices complete resolved ⟨root, rfl⟩
  · funext v
    apply propext
    change grammarRelation data resolved v (resolved.target v) ↔ data.escape v
    by_cases root : v = h
    · subst v
      rw [resolved.root]
      exact ⟨fun edge => False.elim (grammar_loopless data vertices complete resolved edge),
        fun escape => False.elim (data.rootEscape escape)⟩
    · exact grammar_escape_bit_recovery data vertices complete resolved root

theorem extract_compile_flat_grammar {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    extractFlatGrammar vertices complete
      (grammar_strong data vertices complete (resolveTreeFocus data.tree vertices complete data.focus))
      (grammar_flat data vertices complete (resolveTreeFocus data.tree vertices complete data.focus))
      (fun _ => grammar_loopless data vertices complete (resolveTreeFocus data.tree vertices complete data.focus))
      (grammar_everywhere_valid data vertices complete (resolveTreeFocus data.tree vertices complete data.focus)) = data := by
  let resolved := resolveTreeFocus data.tree vertices complete data.focus
  let E := grammarRelation data resolved
  let strong := grammar_strong data vertices complete resolved
  let flat := grammar_flat data vertices complete resolved
  let loopless : ∀ v, ¬ E v v := fun v => grammar_loopless data vertices complete resolved (x := v)
  let everywhere := grammar_everywhere_valid data vertices complete resolved
  have parentsEq : canonicalDominatorParents vertices complete (strong h) =
      grammarDominatorParents data vertices complete resolved :=
    dominator_parents_ext _ _ (dominator_parent_unique (strong h) _ _)
  have escapesEq : canonicalConeEscapes vertices complete strong flat everywhere =
      grammarConeEscapes data vertices complete resolved :=
    cone_escape_targets_ext _ _ (cone_escape_targets_unique _ _)
  change grammarOfFlatCertificates vertices complete strong flat loopless
    (canonicalDominatorParents vertices complete (strong h))
    (canonicalConeEscapes vertices complete strong flat everywhere) = data
  rw [parentsEq, escapesEq]
  exact flat_certificate_data_recovery data vertices complete resolved

/-- Valid flat graphs, with the original graph predicate retained. -/
def ValidFlatGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧
    (∀ v, ¬ E v v) ∧ (∀ root, T1T2Collapse E root)}

noncomputable def grammarToFlatGraph {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (data : FlatGrammarData V h) : ValidFlatGraph V h :=
  ⟨compileFlatGrammar data vertices complete,
    grammar_strong data vertices complete _, grammar_flat data vertices complete _,
    (fun _ => grammar_loopless data vertices complete _), grammar_everywhere_valid data vertices complete _⟩

noncomputable def flatGraphToGrammar {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (graph : ValidFlatGraph V h) : FlatGrammarData V h :=
  extractFlatGrammar vertices complete graph.property.1 graph.property.2.1
    graph.property.2.2.1 graph.property.2.2.2

/-- The exact two-sided grammar bijection, not just a validity test or
an extraction certificate that presupposes the original dominators. -/
theorem flat_grammar_bijection {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    (∀ data : FlatGrammarData V h,
      flatGraphToGrammar vertices complete (grammarToFlatGraph vertices complete data) = data) ∧
    (∀ graph : ValidFlatGraph V h,
      grammarToFlatGraph vertices complete (flatGraphToGrammar vertices complete graph) = graph) := by
  constructor
  · exact fun data => extract_compile_flat_grammar data vertices complete
  · intro graph
    apply Subtype.ext
    exact compile_extract_flat_grammar vertices complete graph.property.1 graph.property.2.1
      graph.property.2.2.1 graph.property.2.2.2

end ReducibleFlow.Formal

