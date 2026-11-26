module
public import ChainMarkedGrammar
public import TreeRelabeling
public import GraphRelabeling
public import ChainConeRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def relabeledGrammarFocus (iso : LabelIso V W) (focus : V → Option V) (v : W) : Option W :=
  Option.map iso.forward (focus (iso.backward v))

theorem relabeled_grammar_focus_some (iso : LabelIso V W) (focus : V → Option V) (a b : W) :
    relabeledGrammarFocus iso focus a = some b ↔ focus (iso.backward a) = some (iso.backward b) :=
  label_iso_option_some iso _ b

theorem relabeled_grammar_focus_absent (iso : LabelIso V W) (focus : V → Option V) (v : W) :
    relabeledGrammarFocus iso focus v = none ↔ focus (iso.backward v) = none :=
  option_map_absent iso.forward _

theorem label_iso_nonroot {h : V} (iso : LabelIso V W) (v : W) :
    v ≠ iso.forward h ↔ iso.backward v ≠ h := by
  constructor
  · intro different same
    exact different ((iso.right_inverse v).symm.trans (congrArg iso.forward same))
  · intro different same
    exact different ((congrArg iso.backward same).trans (iso.left_inverse h))

theorem relabeled_grammar_focus_arc {h : V} (iso : LabelIso V W)
    (focus : V → Option V) (a b : W) :
    GrammarFocusArc (h := iso.forward h) (relabeledGrammarFocus iso focus) a b ↔
      GrammarFocusArc (h := h) focus (iso.backward a) (iso.backward b) :=
  and_congr (label_iso_nonroot iso a) (relabeled_grammar_focus_some iso focus a b)

def transportFlatGrammar {h : V} (iso : LabelIso V W) (data : FlatGrammarData V h) :
    FlatGrammarData W (iso.forward h) where
  tree := transportParentTree iso data.tree
  focus := relabeledGrammarFocus iso data.focus
  rootFocus := by simp [relabeledGrammarFocus, iso.left_inverse, data.rootFocus]
  siblings := by
    intro x y different focused
    have source := data.siblings (iso.backward x) (iso.backward y)
      ((label_iso_nonroot iso x).mp different) ((relabeled_grammar_focus_some iso data.focus x y).mp focused)
    refine ⟨(relabeled_tree_child_iff iso data.tree _ y).mpr ?_, ?_⟩
    · simpa only [transportParentTree, relabeledParent, iso.left_inverse] using source.1
    · exact fun same => source.2 (congrArg iso.backward same)
  acyclicFocus := by
    intro a b edge back
    exact data.acyclicFocus _ _ ((relabeled_grammar_focus_arc iso data.focus a b).mp edge)
      (reach_map iso.backward (fun x y arc => (relabeled_grammar_focus_arc iso data.focus x y).mp arc) back)
  direct := fun v => data.direct (iso.backward v)
  rootDirect := by simpa only [iso.left_inverse] using data.rootDirect
  directOrTwo := by
    intro p c child
    rcases data.directOrTwo (iso.backward p) (iso.backward c)
      ((relabeled_tree_child_iff iso data.tree p c).mp child) with direct | branch
    · exact Or.inl direct
    · obtain ⟨d, e, firstChild, secondChild, distinct, firstFocus, secondFocus⟩ := branch
      refine Or.inr ⟨iso.forward d, iso.forward e, ?_, ?_, ?_, ?_, ?_⟩
      · apply (relabeled_tree_child_iff iso data.tree p (iso.forward d)).mpr
        simpa only [iso.left_inverse] using firstChild
      · apply (relabeled_tree_child_iff iso data.tree p (iso.forward e)).mpr
        simpa only [iso.left_inverse] using secondChild
      · exact fun same => distinct (label_iso_injective iso same)
      · apply (relabeled_grammar_focus_some iso data.focus _ c).mpr
        simpa only [iso.left_inverse] using firstFocus
      · apply (relabeled_grammar_focus_some iso data.focus _ c).mpr
        simpa only [iso.left_inverse] using secondFocus
  directReach := by
    intro p c child
    obtain ⟨d, atLevel, direct, path⟩ := data.directReach (iso.backward p) (iso.backward c)
      ((relabeled_tree_child_iff iso data.tree p c).mp child)
    refine ⟨iso.forward d, ?_, ?_, ?_⟩
    · apply (relabeled_tree_child_iff iso data.tree p (iso.forward d)).mpr
      simpa only [iso.left_inverse] using atLevel
    · simpa only [iso.left_inverse] using direct
    · have mapped := reach_map iso.forward (fun a b arc =>
        (relabeled_grammar_focus_arc iso data.focus (iso.forward a) (iso.forward b)).mpr
          (by simpa only [iso.left_inverse] using arc)) path
      simpa only [iso.right_inverse] using mapped
  escape := fun v => data.escape (iso.backward v)
  rootEscape := by simpa only [iso.left_inverse] using data.rootEscape
  childlessEscape := by
    intro v different childless
    apply data.childlessEscape (iso.backward v) ((label_iso_nonroot iso v).mp different)
    intro c child
    apply childless (iso.forward c)
    apply (relabeled_tree_child_iff iso data.tree v (iso.forward c)).mpr
    simpa only [iso.left_inverse] using child

def transportFlatGrammarAt {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) : FlatGrammarData W j :=
  roots ▸ transportFlatGrammar iso data

theorem transported_grammar_parent {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) :
    (transportFlatGrammarAt iso roots data).tree.parent = relabeledParent iso data.tree := by
  cases roots
  rfl

theorem transported_grammar_focus {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) :
    (transportFlatGrammarAt iso roots data).focus = relabeledGrammarFocus iso data.focus := by
  cases roots
  rfl

theorem transported_grammar_direct {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) :
    (transportFlatGrammarAt iso roots data).direct = fun v => data.direct (iso.backward v) := by
  cases roots
  rfl

theorem transported_grammar_escape {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) :
    (transportFlatGrammarAt iso roots data).escape = fun v => data.escape (iso.backward v) := by
  cases roots
  rfl

theorem transported_grammar_roundtrip {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) :
    transportFlatGrammarAt iso.symm (label_iso_backward_root iso roots)
      (transportFlatGrammarAt iso roots data) = data := by
  apply flat_grammar_data_ext
  · refine (transported_grammar_parent iso.symm (label_iso_backward_root iso roots) _).trans ?_
    funext v
    change iso.backward ((transportFlatGrammarAt iso roots data).tree.parent (iso.forward v)) = _
    refine (congrArg iso.backward (congrFun (transported_grammar_parent iso roots data) (iso.forward v))).trans ?_
    simp only [relabeledParent, iso.left_inverse]
  · refine (transported_grammar_focus iso.symm (label_iso_backward_root iso roots) _).trans ?_
    funext v
    change Option.map iso.backward ((transportFlatGrammarAt iso roots data).focus (iso.forward v)) = _
    refine (congrArg (Option.map iso.backward)
      (congrFun (transported_grammar_focus iso roots data) (iso.forward v))).trans ?_
    change Option.map iso.backward (Option.map iso.forward
      (data.focus (iso.backward (iso.forward v)))) = data.focus v
    rw [iso.left_inverse]
    exact label_iso_option_roundtrip iso _
  · refine (transported_grammar_direct iso.symm (label_iso_backward_root iso roots) _).trans ?_
    funext v
    exact (congrFun (transported_grammar_direct iso roots data) (iso.forward v)).trans
      (congrArg data.direct (iso.left_inverse v))
  · refine (transported_grammar_escape iso.symm (label_iso_backward_root iso roots) _).trans ?_
    funext v
    exact (congrFun (transported_grammar_escape iso roots data) (iso.forward v)).trans
      (congrArg data.escape (iso.left_inverse v))

theorem relabeled_tree_cone_iff {h : V} (iso : LabelIso V W)
    (tree : RootedParentTree V h) (a b : W) :
    TreeCone (transportParentTree iso tree) a b ↔ TreeCone tree (iso.backward a) (iso.backward b) := by
  constructor
  · exact reach_map iso.backward (fun x y edge => (relabeled_tree_arc_iff iso tree x y).mp edge)
  · intro path
    have mapped := reach_map iso.forward (fun x y edge =>
      (relabeled_tree_arc_iff iso tree (iso.forward x) (iso.forward y)).mpr
        (by simpa only [iso.left_inverse] using edge)) path
    change Reach (RelabeledTreeArc iso tree) a b
    simpa only [iso.right_inverse] using mapped

theorem transported_grammar_all_up_iff {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : FlatGrammarData V h) (point : W) :
    AllUpTreeChain (transportFlatGrammarAt iso roots data).tree
      (transportFlatGrammarAt iso roots data).focus point ↔
        AllUpTreeChain data.tree data.focus (iso.backward point) := by
  cases roots
  constructor
  · intro chain p member different
    have mappedMember : TreeCone (transportParentTree iso data.tree) (iso.forward p) point :=
      (relabeled_tree_cone_iff iso data.tree _ point).mpr (by simpa only [iso.left_inverse] using member)
    have absent := (relabeled_grammar_focus_absent iso data.focus (iso.forward p)).mp
      (chain (iso.forward p) mappedMember (fun same => different (label_iso_injective iso same)))
    simpa only [iso.left_inverse] using absent
  · intro chain p member different
    apply (relabeled_grammar_focus_absent iso data.focus p).mpr
    exact chain (iso.backward p) ((relabeled_tree_cone_iff iso data.tree p point).mp member)
      ((label_iso_nonroot iso p).mp different)

def transportChainMarkedGrammar {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : ChainMarkedGrammar V h) : ChainMarkedGrammar W j :=
  ⟨(transportFlatGrammarAt iso roots data.val.fst, iso.forward data.val.snd),
    (fun same => data.property.1 (label_iso_injective iso (same.trans roots.symm))),
    (transported_grammar_all_up_iff iso roots data.val.fst _).mpr
      (by simpa only [iso.left_inverse] using data.property.2)⟩

theorem transported_chain_grammar_roundtrip {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (data : ChainMarkedGrammar V h) :
    transportChainMarkedGrammar iso.symm (label_iso_backward_root iso roots)
      (transportChainMarkedGrammar iso roots data) = data := by
  apply Subtype.ext
  exact Prod.ext (transported_grammar_roundtrip iso roots data.val.fst) (iso.left_inverse data.val.snd)

theorem chain_marked_grammar_count_relabel {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) :
    finiteCardinality ⟨chainMarkedGrammarListing source h⟩ =
      finiteCardinality ⟨chainMarkedGrammarListing target j⟩ := by
  apply cardinality_bijection _ _ (transportChainMarkedGrammar iso roots)
    (transportChainMarkedGrammar iso.symm (label_iso_backward_root iso roots))
  · exact transported_chain_grammar_roundtrip iso roots
  · intro data
    apply Subtype.ext
    exact Prod.ext (transported_grammar_roundtrip iso.symm (label_iso_backward_root iso roots) data.val.fst)
      (iso.right_inverse data.val.snd)

theorem chain_marked_graph_count_relabel {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) :
    finiteCardinality (chain_marked_flat_graphs_finite source h) =
      finiteCardinality (chain_marked_flat_graphs_finite target j) := by
  rw [chain_marked_graph_grammar_count, chain_marked_graph_grammar_count]
  exact chain_marked_grammar_count_relabel source target iso roots

end ReducibleFlow.Formal

