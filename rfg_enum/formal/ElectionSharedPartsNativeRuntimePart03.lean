module
public import ElectionRMTCyclicOrientedGraphProducts
public import ElectionSharedPartsNativeRuntimePart02
import all ElectionSharedPartsNativeRuntimePart02

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

section
open Classical

/-- Every independently supplied original graph gives the genuine UEE
child graph on its whole physical fibre. Ambient properties are derived. -/
noncomputable def electionUEEWordPhysicalChildren {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) :
    ElectionUEEIndependentPhysicalChildren (electionUEEWordPhysicalFrame data) := by
  intro root
  let original:=electionUEEWordTagGraph data root.val.fst
  let labels:=electionUEEWordFibreLabels data root
  let E:=transportedRelation labels.symm original.graph
  have iso:=transportedRelationIso labels.symm original.graph
  refine ⟨E,(fun v=>original.loopless (labels.forward v)),?_⟩
  exact election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM original.vertices
    (subtypeListing (electionUEEWordStockListing data) (fun v=>(electionUEEWordPhysicalFrame data).owner v=root))
    iso original.loopless original.uee

/-- The actual complete base order is parent followed by ALL ordered
child roots, each exactly once. No cycle decomposition is assumed. -/
noncomputable def electionUEEWordBaseOrder {n : Nat} (positive : 0<n) (data : Fin n→ElectionUEEFiniteRootedGraph) :
    RootedCycleOrder (subtypeListing (electionUEEWordStockListing data) (electionUEEWordPhysicalFrame data).base)
      (electionUEEParentBaseVertex (electionUEEWordParentFrame positive data)) := by
  let tags:=sumListing unitListing (finListing n)
  let bases:=subtypeListing (electionUEEWordStockListing data) (electionUEEWordPhysicalFrame data).base
  let labels:=electionUEEWordBaseLabels data
  have unique: (tags.elements.map labels.backward).Nodup:=nodup_map_on tags.nodup
    (fun a _ b _ same=>label_iso_injective labels.symm same)
  have perm:(tags.elements.map labels.backward).Perm bases.elements:=
    (List.perm_ext_iff_of_nodup unique bases.nodup).mpr (by
      intro b
      exact ⟨fun _=>bases.complete b,fun _=>List.mem_map.mpr ⟨labels.forward b,tags.complete _,labels.left_inverse b⟩⟩)
  refine ⟨(finListing n).elements.map (fun i=>labels.backward (Sum.inr i)),?_⟩
  have actual:(labels.backward (Sum.inl ())::(finListing n).elements.map (fun i=>labels.backward (Sum.inr i))).Perm bases.elements:=by
    simpa only [tags,sumListing,unitListing,List.map_append,List.map_map,List.map_cons,List.map_nil,List.cons_append,List.nil_append,Function.comp_def] using perm
  have parentPoint:labels.backward (Sum.inl ())=electionUEEParentBaseVertex (electionUEEWordParentFrame positive data):=rfl
  rw [parentPoint] at actual
  exact actual

/-- Independent source built from the supplied original child graphs,
with the genuine nonempty directed base word and singleton parent. -/
noncomputable def electionUEEWordSequenceSource {n : Nat} (positive : 0<n) (data : Fin n→ElectionUEEFiniteRootedGraph) :
    ElectionUEEParentSequenceSource (electionUEEWordStockListing data) (electionUEEWordParent data) :=
  ⟨electionUEEWordParentFrame positive data,electionUEEWordBaseOrder positive data,electionUEEWordPhysicalChildren data⟩

/-- The compiled child represents EXACTLY the supplied original
rooted graph class, with all vertices, edges and the actual root. -/
theorem election_UEE_ENTIRE_independent_WORD_compiler_retains_EVERY_supplied_original_CHILD_CLASS
    {n : Nat} (positive : 0<n) (data : Fin n→ElectionUEEFiniteRootedGraph) (i : Fin n) :
    electionUEESequenceChildAtom (electionUEEWordStockListing data) (electionUEEWordParent data)
      (electionUEEWordSequenceSource positive data) ((electionUEEWordBaseLabels data).backward (Sum.inr i))=
        Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (data i) := by
  apply Quotient.sound
  let root:=(electionUEEWordBaseLabels data).backward (Sum.inr i)
  let labels:=electionUEEWordFibreLabels data root
  refine ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun _ _=>Iff.rfl⟩,?_⟩
  exact election_UEE_ENTIRE_independent_WORD_fibre_coordinate_MAP_preserves_original_ROOT data root

/-- The ENTIRE independently supplied order of child classes is
retained; the construction inserts no graph class or orientation factor. -/
theorem election_UEE_ENTIRE_independent_WORD_compiler_recovers_ENTIRE_supplied_CLASS_WORD
    {n : Nat} (positive : 0<n) (data : Fin n→ElectionUEEFiniteRootedGraph) :
    electionUEESequenceClassWord (electionUEEWordStockListing data) (electionUEEWordParent data)
      (electionUEEWordSequenceSource positive data)=
      (finListing n).elements.map (fun i=>Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (data i)) := by
  change ((finListing n).elements.map (fun i=>(electionUEEWordBaseLabels data).backward (Sum.inr i))).map
    (fun root : {v : ElectionUEEWordStock data//(electionUEEWordPhysicalFrame data).base v}=>
      electionUEESequenceChildAtom (electionUEEWordStockListing data) (electionUEEWordParent data)
        (electionUEEWordSequenceSource positive data) root)=_
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact election_UEE_ENTIRE_independent_WORD_compiler_retains_EVERY_supplied_original_CHILD_CLASS positive data i

noncomputable def electionUEEWordRepresentatives (word : List ElectionUEERootedChildClass) (i : Fin word.length) : ElectionUEEFiniteRootedGraph :=
  Classical.choose (Quotient.exists_rep word[i.val])

theorem election_UEE_ENTIRE_supplied_CLASS_WORD_representatives_recover_EVERY_original_CLASS
    (word : List ElectionUEERootedChildClass) (i : Fin word.length) :
    Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (electionUEEWordRepresentatives word i)=word[i.val] :=
  Classical.choose_spec (Quotient.exists_rep word[i.val])

/-- EVERY nonempty original child-class word has a genuine independent
sequence source, on actual finite original physical populations. -/
theorem election_UEE_ENTIRE_EVERY_NONEMPTY_original_CHILD_CLASS_WORD_has_independent_physical_SEQUENCE_realization
    (word : List ElectionUEERootedChildClass) (nonempty : word≠[]) :
    ∃ (V : Type) (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent),
      electionUEESequenceClassWord vertices parent source=word := by
  have positive:0<word.length:=by
    have notZero:word.length≠0:=fun zero=>nonempty (List.length_eq_zero_iff.mp zero)
    omega
  let data:=electionUEEWordRepresentatives word
  refine ⟨ElectionUEEWordStock data,electionUEEWordStockListing data,electionUEEWordParent data,
    electionUEEWordSequenceSource positive data,?_⟩
  calc
    _=(finListing word.length).elements.map (fun i=>Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (data i)):=
      election_UEE_ENTIRE_independent_WORD_compiler_recovers_ENTIRE_supplied_CLASS_WORD positive data
    _=(finListing word.length).elements.map (fun i=>word[i.val]):=List.map_congr_left
      (fun i _=>election_UEE_ENTIRE_supplied_CLASS_WORD_representatives_recover_EVERY_original_CLASS word i)
    _=word:=by
      apply List.ext_getElem
      · rw [List.length_map,fin_listing_length]
      · intro i left right
        simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

/-- Relabel a DIRECT original UEE branch onto ANY finite physical
stock with a specified root-preserving label bijection. -/
noncomputable def electionUEEOriginalBranchRelabel {V W : Type}
    (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (labels : LabelIso V W) (atRoot : labels.forward parent=targetParent)
    (graph : ElectionUEEOriginalRootBranchGraph V parent) : ElectionUEEOriginalRootBranchGraph W targetParent := by
  let ambient:=((electionUEEOriginalRootBranchAmbientLabels vertices parent).forward graph).val
  let target:=electionAVOriginalRootBranchRelabel vertices targets parent targetParent labels atRoot ambient
  have valid:=election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM
    vertices targets (transportedRelationIso labels graph.val) graph.property.1 graph.property.2.1
  exact ⟨target.val,target.property.1,valid,target.property.2.2.2.1,target.property.2.2.2.2⟩

/-- EVERY weight-valid nonempty word is realized on the SAME original
stock and parent, rather than only on a convenient isomorphic carrier. -/
theorem election_UEE_ENTIRE_EVERY_weight_valid_CLASS_WORD_realized_BY_original_BRANCH_on_SAME_physical_STOCK
    {V : Type} (vertices : FiniteListing V) (parent : V) (word : List ElectionUEERootedChildClass)
    (nonempty : word≠[]) (population : (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length) :
    ∃ graph : ElectionUEEOriginalRootBranchGraph V parent,electionUEEOriginalBranchClassWord vertices parent graph=word := by
  obtain ⟨W,stock,root,source,supplied⟩:=
    election_UEE_ENTIRE_EVERY_NONEMPTY_original_CHILD_CLASS_WORD_has_independent_physical_SEQUENCE_realization word nonempty
  let original:=(electionUEEOriginalBranchSequenceLabels stock root).backward source
  have recovered:electionUEEOriginalBranchClassWord stock root original=word:=by
    exact (congrArg (electionUEESequenceClassWord stock root)
      ((electionUEEOriginalBranchSequenceLabels stock root).right_inverse source)).trans supplied
  have total:=election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_total_WEIGHT_IS_ENTIRE_original_private_POPULATION stock root source
  have weights:=congrArg (fun w=>(w.map electionUEERootedChildClassWeight).sum+1) supplied
  have sameSize:stock.elements.length=vertices.elements.length:=total.symm.trans (weights.trans population)
  let labels:=equalSizeRootedLabelIso stock vertices sameSize root parent
  have atRoot:labels.forward root=parent:=equal_size_rooted_labels stock vertices sameSize
  let result:=electionUEEOriginalBranchRelabel stock vertices root parent labels atRoot original
  let iso:GraphIso original.val result.val:=transportedRelationIso labels original.val
  have classes:=(election_UEE_ENTIRE_ALL_original_BRANCH_graph_ISOMORPHISM_IFF_actual_weighted_CHILD_CLASS_WORD_equality
    stock vertices root parent original result).mp ⟨iso,atRoot⟩
  exact ⟨result,classes.symm.trans recovered⟩

/-- EVERY weight-valid independent word occurs, on the exact original
stock. Surjectivity follows from the actual independent compiler above. -/
theorem election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_SURJECTIVE
    {V : Type} (vertices : FiniteListing V) (parent : V)
    (word : {word : List ElectionUEERootedChildClass//word≠[] ∧
      (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length}) :
    ∃ graph : Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent),
      electionUEEOriginalBranchWeightedWordCode vertices parent graph=word := by
  obtain ⟨graph,recovers⟩:=election_UEE_ENTIRE_EVERY_weight_valid_CLASS_WORD_realized_BY_original_BRANCH_on_SAME_physical_STOCK
    vertices parent word.val word.property.1 word.property.2
  exact ⟨Quotient.mk _ graph,Subtype.ext recovers⟩

/-- BOTH complete original branch-class/independent weighted-word maps,
with BOTH inverses. No image restriction, realizability premise or desired
coefficient is added to the word domain. -/
noncomputable def electionUEEOriginalBranchWeightedWordLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent))
      {word : List ElectionUEERootedChildClass//word≠[] ∧
        (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length} where
  forward:=electionUEEOriginalBranchWeightedWordCode vertices parent
  backward word:=Classical.choose (election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_SURJECTIVE vertices parent word)
  left_inverse graph:=election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_INJECTIVE vertices parent _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_SURJECTIVE vertices parent
      (electionUEEOriginalBranchWeightedWordCode vertices parent graph)))
  right_inverse word:=Classical.choose_spec
    (election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_SURJECTIVE vertices parent word)

/-- Every independent word of the required total weight belongs to a
finite stock. This listing witnesses finiteness, not a native evaluator. -/
noncomputable def electionUEEIndependentWeightedChildWordsListing {V : Type} (vertices : FiniteListing V) (parent : V) :
    FiniteListing {word : List ElectionUEERootedChildClass//word≠[] ∧
      (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length} :=
  listingFromCover ((quotientListing (electionUEEOriginalBranchGraphListing vertices parent)
    (electionUEEOriginalBranchIsomorphismSetoid V parent)).elements.map
      (electionUEEOriginalBranchWeightedWordLabels vertices parent).forward) (by
        intro word
        exact List.mem_map.mpr ⟨(electionUEEOriginalBranchWeightedWordLabels vertices parent).backward word,
          (quotientListing (electionUEEOriginalBranchGraphListing vertices parent)
            (electionUEEOriginalBranchIsomorphismSetoid V parent)).complete _,
          (electionUEEOriginalBranchWeightedWordLabels vertices parent).right_inverse word⟩)

/-- ENTIRE all-stock original UNLABELED branch class count is the
count of ALL NONEMPTY words of actual rooted-child graph classes with
exact original total weight. No assumed grammar or finite prefix occurs. -/
theorem election_UEE_ENTIRE_ALL_original_UNLABELED_BRANCH_count_IS_ALL_weight_valid_NONEMPTY_ROOTED_CHILD_CLASS_WORD_count
    {V : Type} (vertices : FiniteListing V) (parent : V) :
    finiteCardinality ⟨quotientListing (electionUEEOriginalBranchGraphListing vertices parent)
      (electionUEEOriginalBranchIsomorphismSetoid V parent)⟩=
    finiteCardinality ⟨electionUEEIndependentWeightedChildWordsListing vertices parent⟩ := by
  let iso:=electionUEEOriginalBranchWeightedWordLabels vertices parent
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- Both ENTIRE branch-class/independent word inverses are retained
as the load-bearing ordinary sequence counting interface. -/
theorem election_UEE_ENTIRE_original_BRANCH_CLASS_and_ALL_independent_weighted_WORDS_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (parent : V) :
    (∀ graph : Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent),
      (electionUEEOriginalBranchWeightedWordLabels vertices parent).backward
        ((electionUEEOriginalBranchWeightedWordLabels vertices parent).forward graph)=graph) ∧
    (∀ word : {word : List ElectionUEERootedChildClass//word≠[] ∧
        (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length},
      (electionUEEOriginalBranchWeightedWordLabels vertices parent).forward
        ((electionUEEOriginalBranchWeightedWordLabels vertices parent).backward word)=word) :=
  ⟨(electionUEEOriginalBranchWeightedWordLabels vertices parent).left_inverse,
    (electionUEEOriginalBranchWeightedWordLabels vertices parent).right_inverse⟩

end

section
open Classical

/-- Rooted original graph viewed on its SAME complete finite stock,
including the original root. -/
noncomputable def electionUEECanonicalRootedGraphData {n : Nat} (graph : ElectionUEEOriginalRootedGraph (Fin n)) : ElectionUEEFiniteRootedGraph where
  carrier:=Sum Unit (Fin n)
  vertices:=sumListing unitListing (finListing n)
  root:=Sum.inl ()
  graph:=graph.val
  loopless:=graph.property.1
  uee:=graph.property.2

noncomputable def electionUEECanonicalRootedAtom {n : Nat} (graph : ElectionUEEOriginalRootedGraph (Fin n)) : ElectionUEERootedChildClass :=
  Quotient.mk _ (electionUEECanonicalRootedGraphData graph)

theorem election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_weight_IS_original_PRIVATE_SIZE_plus_ONE
    {n : Nat} (graph : ElectionUEEOriginalRootedGraph (Fin n)) :
    electionUEERootedChildClassWeight (electionUEECanonicalRootedAtom graph)=n+1 := by
  change (sumListing unitListing (finListing n)).elements.length=n+1
  simp only [sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
  omega

/-- Original rooted graph class maps to its ACTUAL weight-(n+1) atom. -/
noncomputable def electionUEECanonicalRootedAtomCode (n : Nat) :
    Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n))→
      {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=n+1} :=
  Quotient.lift (fun graph=>⟨electionUEECanonicalRootedAtom graph,
    election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_weight_IS_original_PRIVATE_SIZE_plus_ONE graph⟩) (by
      intro first second related
      apply Subtype.ext
      exact Quotient.sound related)

theorem election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_INJECTIVE
    (n : Nat) (first second : Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n)))
    (same : electionUEECanonicalRootedAtomCode n first=electionUEECanonicalRootedAtomCode n second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      have related:electionUEEFiniteRootedGraphIsomorphismSetoid.r
          (electionUEECanonicalRootedGraphData first) (electionUEECanonicalRootedGraphData second):=
        Quotient.exact (congrArg Subtype.val same)
      exact related

/-- EVERY actual weight-(n+1) child class has a representative on the
original canonical stock with its actual root preserved. -/
theorem election_UEE_ENTIRE_EVERY_weighted_CHILD_CLASS_has_original_CANONICAL_rooted_representative
    (n : Nat) (atom : ElectionUEERootedChildClass) (weight : electionUEERootedChildClassWeight atom=n+1) :
    ∃ graph : ElectionUEEOriginalRootedGraph (Fin n),electionUEECanonicalRootedAtom graph=atom := by
  induction atom using Quotient.inductionOn with
  | h data=>
    let target:=sumListing unitListing (finListing n)
    have size:data.vertices.elements.length=target.elements.length:=by
      change data.vertices.elements.length=n+1 at weight
      simp only [target,sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
      omega
    let labels:=equalSizeRootedLabelIso data.vertices target size data.root (Sum.inl ())
    have atRoot:labels.forward data.root=Sum.inl ():=equal_size_rooted_labels data.vertices target size
    let graph : ElectionUEEOriginalRootedGraph (Fin n):=⟨transportedRelation labels data.graph,
      (fun v=>data.loopless (labels.backward v)),
      election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM data.vertices target
        (transportedRelationIso labels data.graph) data.loopless data.uee⟩
    refine ⟨graph,Quotient.sound ?_⟩
    let iso:GraphIso graph.val data.graph:=(transportedRelationIso labels data.graph).symm
    exact ⟨iso,(congrArg labels.backward atRoot).symm.trans (labels.left_inverse data.root)⟩

theorem election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_SURJECTIVE
    (n : Nat) (atom : {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=n+1}) :
    ∃ graph : Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n)),electionUEECanonicalRootedAtomCode n graph=atom := by
  obtain ⟨graph,same⟩:=election_UEE_ENTIRE_EVERY_weighted_CHILD_CLASS_has_original_CANONICAL_rooted_representative n atom.val atom.property
  exact ⟨Quotient.mk _ graph,Subtype.ext same⟩

/-- BOTH genuine finite graded atom/original rooted graph CLASS maps.
The +ONE is the actual child root, not a stipulated coefficient shift. -/
noncomputable def electionUEECanonicalRootedAtomLabels (n : Nat) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n)))
      {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=n+1} where
  forward:=electionUEECanonicalRootedAtomCode n
  backward atom:=Classical.choose (election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_SURJECTIVE n atom)
  left_inverse graph:=election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_INJECTIVE n _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_SURJECTIVE n
      (electionUEECanonicalRootedAtomCode n graph)))
  right_inverse atom:=Classical.choose_spec (election_UEE_ENTIRE_original_CANONICAL_rooted_CLASS_atom_CODE_IS_SURJECTIVE n atom)

noncomputable def electionUEEGradedChildClassListing : (n : Nat)→
    FiniteListing {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=n}
  | 0=>⟨[],List.nodup_nil,by
      intro atom
      have positive:=election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE atom.val
      rw [atom.property] at positive
      omega⟩
  | n+1=>listingFromCover ((quotientListing (electionUEEOriginalRootedGraphListing (finListing n))
      (electionUEEOriginalRootedIsomorphismSetoid (Fin n))).elements.map (electionUEECanonicalRootedAtomLabels n).forward) (by
        intro atom
        exact List.mem_map.mpr ⟨(electionUEECanonicalRootedAtomLabels n).backward atom,
          (quotientListing (electionUEEOriginalRootedGraphListing (finListing n))
            (electionUEEOriginalRootedIsomorphismSetoid (Fin n))).complete _,
          (electionUEECanonicalRootedAtomLabels n).right_inverse atom⟩)

/-- A(n) counts the original rooted UEE graphs on n PRIVATE vertices. -/
noncomputable def electionUEEOriginalRootedUnlabeledNumber (n : Nat) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalRootedGraphListing (finListing n))
    (electionUEEOriginalRootedIsomorphismSetoid (Fin n))⟩

/-- B(n) counts ACTUAL rooted-child graph classes of total size n. -/
noncomputable def electionUEEActualGradedChildNumber (n : Nat) : Nat :=
  finiteCardinality ⟨electionUEEGradedChildClassListing n⟩

/-- The ENTIRE original B=xA shift, derived from both actual class
inverse maps and the original root population at EVERY order. -/
theorem election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA
    (n : Nat) : electionUEEActualGradedChildNumber (n+1)=electionUEEOriginalRootedUnlabeledNumber n := by
  let iso:=electionUEECanonicalRootedAtomLabels n
  exact (cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

theorem election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO : electionUEEActualGradedChildNumber 0=0 := by
  rw [electionUEEActualGradedChildNumber,cardinality_from_listing _ (electionUEEGradedChildClassListing 0)]
  rfl

/-- A[0]=ONE follows from the actual original rooted singleton stock. -/
theorem election_UEE_ENTIRE_original_ROOTED_unlabeled_ZERO_private_count_IS_ONE : electionUEEOriginalRootedUnlabeledNumber 0=1 := by
  have singleton:∀ v : Sum Unit (Fin 0),v=Sum.inl ():=by
    intro v
    cases v with
    | inl p=>cases p;rfl
    | inr i=>exact Fin.elim0 i
  have valid:ElectionOriginalUniqueEntryEdge (fun (_ _ : Sum Unit (Fin 0))=>False):=by
    refine ⟨?_,?_⟩
    · intro a b
      have same:a=b:=(singleton a).trans (singleton b).symm
      cases same
      exact Reach.refl
    · intro root t different
      exact False.elim (different ((singleton t).trans (singleton root).symm))
  let graph:ElectionUEEOriginalRootedGraph (Fin 0):=⟨fun _ _=>False,(fun _ edge=>edge),valid⟩
  have unique:∀ other : ElectionUEEOriginalRootedGraph (Fin 0),other=graph:=by
    intro other
    apply Subtype.ext
    funext a b
    have same:b=a:=(singleton b).trans (singleton a).symm
    cases same
    exact propext ⟨other.property.1 a,False.elim⟩
  let center:=Quotient.mk (electionUEEOriginalRootedIsomorphismSetoid (Fin 0)) graph
  let listing:FiniteListing (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin 0))):={
    elements:=[center]
    nodup:=by simp
    complete:=by
      intro orbit
      induction orbit using Quotient.inductionOn with
      | h other=>rw [unique other];exact List.mem_singleton.mpr rfl}
  exact cardinality_from_listing _ listing

abbrev ElectionUEENonemptyChildWords (n : Nat) :=
  {word : List ElectionUEERootedChildClass//word≠[] ∧ (word.map electionUEERootedChildClassWeight).sum=n}

abbrev ElectionUEEAllChildWords (n : Nat) :=
  {word : List ElectionUEERootedChildClass//(word.map electionUEERootedChildClassWeight).sum=n}

/-- The original physical stock has precisely ONE distinguished root.
This reconciles its exact population equation with ordinary word degree. -/
noncomputable def electionUEENonemptyWordPopulationLabels (n : Nat) :
    LabelIso {word : List ElectionUEERootedChildClass//word≠[] ∧
        (word.map electionUEERootedChildClassWeight).sum+1=(sumListing unitListing (finListing n)).elements.length}
      (ElectionUEENonemptyChildWords n) where
  forward word:=⟨word.val,word.property.1,by
    have size:=word.property.2
    simp only [sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length] at size
    omega⟩
  backward word:=⟨word.val,word.property.1,by
    simp only [sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
    rw [word.property.2]
    omega⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

noncomputable def electionUEENonemptyChildWordsListing (n : Nat) : FiniteListing (ElectionUEENonemptyChildWords n) :=
  let source:=electionUEEIndependentWeightedChildWordsListing (sumListing unitListing (finListing n)) (Sum.inl ())
  let labels:=electionUEENonemptyWordPopulationLabels n
  listingFromCover (source.elements.map labels.forward) (fun word=>
    List.mem_map.mpr ⟨labels.backward word,source.complete _,labels.right_inverse word⟩)

noncomputable def electionUEEOriginalBranchUnlabeledNumber (n : Nat) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalBranchGraphListing (sumListing unitListing (finListing n)) (Sum.inl ()))
    (electionUEEOriginalBranchIsomorphismSetoid (Sum Unit (Fin n)) (Sum.inl ()))⟩

noncomputable def electionUEENonemptyChildWordNumber (n : Nat) : Nat :=
  finiteCardinality ⟨electionUEENonemptyChildWordsListing n⟩

/-- The ordinary word degree is EXACTLY the original branch private
population, over ALL sizes and on the actual original graph class stock. -/
theorem election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count
    (n : Nat) : electionUEEOriginalBranchUnlabeledNumber n=electionUEENonemptyChildWordNumber n := by
  let labels:=(electionUEEOriginalBranchWeightedWordLabels (sumListing unitListing (finListing n)) (Sum.inl ())).trans
    (electionUEENonemptyWordPopulationLabels n)
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- There are no hidden zero-size atoms. A word has total weight ZERO
exactly when the ENTIRE word is EMPTY. -/
theorem election_UEE_ENTIRE_actual_child_CLASS_WORD_has_ZERO_weight_IFF_EMPTY
    (word : List ElectionUEERootedChildClass) : (word.map electionUEERootedChildClassWeight).sum=0↔word=[] := by
  constructor
  · intro zero
    cases word with
    | nil=>rfl
    | cons atom rest=>
      have positive:=election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE atom
      simp only [List.map_cons,List.sum_cons] at zero
      omega
  · intro empty
    rw [empty]
    rfl

noncomputable def electionUEEPositiveChildWordLabels (n : Nat) :
    LabelIso (ElectionUEEAllChildWords (n+1)) (ElectionUEENonemptyChildWords (n+1)) where
  forward word:=⟨word.val,(by
    intro empty
    have total:=word.property
    rw [empty] at total
    simp only [List.map_nil,List.sum_nil] at total
    omega),word.property⟩
  backward word:=⟨word.val,word.property.2⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

noncomputable def electionUEEAllChildWordsListing : (n : Nat)→FiniteListing (ElectionUEEAllChildWords n)
  | 0=>{
      elements:=[⟨[],rfl⟩]
      nodup:=by simp
      complete:=by
        intro word
        apply List.mem_singleton.mpr
        exact Subtype.ext ((election_UEE_ENTIRE_actual_child_CLASS_WORD_has_ZERO_weight_IFF_EMPTY word.val).mp word.property)}
  | n+1=>
    let source:=electionUEENonemptyChildWordsListing (n+1)
    let labels:=(electionUEEPositiveChildWordLabels n).symm
    listingFromCover (source.elements.map labels.forward) (fun word=>
      List.mem_map.mpr ⟨labels.backward word,source.complete _,labels.right_inverse word⟩)

noncomputable def electionUEEAllChildWordNumber (n : Nat) : Nat :=
  finiteCardinality ⟨electionUEEAllChildWordsListing n⟩

theorem election_UEE_ENTIRE_ALL_child_WORD_count_ZERO_degree_IS_ONE : electionUEEAllChildWordNumber 0=1 := by
  rw [electionUEEAllChildWordNumber,cardinality_from_listing _ (electionUEEAllChildWordsListing 0)]
  rfl

theorem election_UEE_ENTIRE_original_BRANCH_and_NONEMPTY_WORD_zero_degree_counts_ARE_ZERO :
    electionUEEOriginalBranchUnlabeledNumber 0=0 ∧ electionUEENonemptyChildWordNumber 0=0 := by
  have empty:electionUEENonemptyChildWordNumber 0=0:=cardinality_empty _ (fun word=>
    word.property.1 ((election_UEE_ENTIRE_actual_child_CLASS_WORD_has_ZERO_weight_IFF_EMPTY word.val).mp word.property.2))
  exact ⟨(election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count 0).trans empty,empty⟩

theorem election_UEE_ENTIRE_positive_ALL_WORD_count_IS_original_UNLABELED_BRANCH_count
    (n : Nat) : electionUEEAllChildWordNumber (n+1)=electionUEEOriginalBranchUnlabeledNumber (n+1) := by
  let labels:=electionUEEPositiveChildWordLabels n
  exact (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count (n+1)).symm

abbrev ElectionUEEChildWordHeadTailStock (n : Nat) :=
  Sigma (fun k : Fin (n+1)=>{atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=k.val+1} ×
    ElectionUEEAllChildWords (n-k.val))

/-- Split an ENTIRE independent word at its actual positive-weight
head. The remaining total and head bound are derived from actual weights. -/
noncomputable def electionUEEChildWordToHeadTail (n : Nat) (word : ElectionUEENonemptyChildWords (n+1)) :
    ElectionUEEChildWordHeadTailStock n := by
  rcases word with ⟨word,nonempty,population⟩
  cases word with
  | nil=>exact False.elim (nonempty rfl)
  | cons atom rest=>
    have positive:=election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE atom
    simp only [List.map_cons,List.sum_cons] at population
    let index:Fin (n+1):=⟨electionUEERootedChildClassWeight atom-1,by omega⟩
    exact ⟨index,⟨atom,by dsimp [index];omega⟩,⟨rest,by dsimp [index];omega⟩⟩

/-- Build the independent word from its actual head class and tail. -/
noncomputable def electionUEEChildWordFromHeadTail (n : Nat) (data : ElectionUEEChildWordHeadTailStock n) :
    ElectionUEENonemptyChildWords (n+1) :=
  ⟨data.snd.fst.val::data.snd.snd.val,(by intro empty;cases empty),(by
    simp only [List.map_cons,List.sum_cons]
    rw [data.snd.fst.property,data.snd.snd.property]
    have bound:=data.fst.isLt
    omega)⟩

/-- BOTH complete head/tail allocation maps over ALL actual child
class words of the specified degree, with no conditional grammar. -/
noncomputable def electionUEEChildWordHeadTailLabels (n : Nat) :
    LabelIso (ElectionUEENonemptyChildWords (n+1)) (ElectionUEEChildWordHeadTailStock n) where
  forward:=electionUEEChildWordToHeadTail n
  backward:=electionUEEChildWordFromHeadTail n
  left_inverse word:=by
    rcases word with ⟨word,nonempty,population⟩
    cases word with
    | nil=>exact False.elim (nonempty rfl)
    | cons atom rest=>exact Subtype.ext rfl
  right_inverse data:=by
    have position:(electionUEEChildWordToHeadTail n (electionUEEChildWordFromHeadTail n data)).fst=data.fst:=by
      apply Fin.ext
      change electionUEERootedChildClassWeight data.snd.fst.val-1=data.fst.val
      rw [data.snd.fst.property]
      omega
    have ext:∀ (a b : ElectionUEEChildWordHeadTailStock n),a.fst=b.fst→a.snd.fst.val=b.snd.fst.val→a.snd.snd.val=b.snd.snd.val→a=b:=by
      rintro ⟨i,head,tail⟩ ⟨j,otherHead,otherTail⟩ same heads tails
      cases same
      exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext heads) (Subtype.ext tails))
    exact ext _ data position rfl rfl

/-- The ALL-order original ordinary SEQ convolution is counted from
BOTH independent word head/tail maps and genuine finite graded stocks. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_actual_graded_HEAD_TIMES_remaining_WORD_convolution
    (n : Nat) : electionUEEOriginalBranchUnlabeledNumber (n+1)=
      ((finListing (n+1)).elements.map (fun k=>electionUEEActualGradedChildNumber (k.val+1)*electionUEEAllChildWordNumber (n-k.val))).sum := by
  let fibers:=fun k : Fin (n+1)=>productListing (electionUEEGradedChildClassListing (k.val+1)) (electionUEEAllChildWordsListing (n-k.val))
  let all:=sigmaListing (finListing (n+1)) fibers
  let iso:=electionUEEChildWordHeadTailLabels n
  have classes:electionUEENonemptyChildWordNumber (n+1)=finiteCardinality ⟨all⟩:=
    cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have sigma:=cardinality_sigma (finListing (n+1)) (fun k=>⟨fibers k⟩) ⟨all⟩
  have products:∀ k : Fin (n+1),finiteCardinality ⟨fibers k⟩=
      electionUEEActualGradedChildNumber (k.val+1)*electionUEEAllChildWordNumber (n-k.val):=by
    intro k
    exact cardinality_product _ _ _
  exact (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count (n+1)).trans
    (classes.trans (sigma.trans (congrArg List.sum (List.map_congr_left (fun k _=>products k)))))

/-- B=xA in the original all-order branch convolution, with ALL
coefficients counting actual original rooted/branch graph classes. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_original_ROOTED_count_TIMES_remaining_WORD_convolution
    (n : Nat) : electionUEEOriginalBranchUnlabeledNumber (n+1)=
      ((finListing (n+1)).elements.map (fun k=>electionUEEOriginalRootedUnlabeledNumber k.val*electionUEEAllChildWordNumber (n-k.val))).sum := by
  simpa only [election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA] using
    election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_actual_graded_HEAD_TIMES_remaining_WORD_convolution n

/-- The actual ALL-word count is the unique positive-degree inverse
recurrence for 1/(1-xA), with its original empty-word constant ONE. -/
theorem election_UEE_ENTIRE_ALL_ORDER_actual_WORD_inverse_recurrence_and_original_BRANCH_positive_coefficients :
    electionUEEAllChildWordNumber 0=1 ∧ electionUEEOriginalBranchUnlabeledNumber 0=0 ∧
    (∀ n,electionUEEAllChildWordNumber (n+1)=electionUEEOriginalBranchUnlabeledNumber (n+1)) ∧
    ∀ n,electionUEEAllChildWordNumber (n+1)=
      ((finListing (n+1)).elements.map (fun k=>electionUEEOriginalRootedUnlabeledNumber k.val*electionUEEAllChildWordNumber (n-k.val))).sum :=
  ⟨election_UEE_ENTIRE_ALL_child_WORD_count_ZERO_degree_IS_ONE,
    election_UEE_ENTIRE_original_BRANCH_and_NONEMPTY_WORD_zero_degree_counts_ARE_ZERO.1,
    election_UEE_ENTIRE_positive_ALL_WORD_count_IS_original_UNLABELED_BRANCH_count,
    fun n=>(election_UEE_ENTIRE_positive_ALL_WORD_count_IS_original_UNLABELED_BRANCH_count n).trans
      (election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_original_ROOTED_count_TIMES_remaining_WORD_convolution n)⟩

/-- ALL coefficients of the inverse recurrence are uniquely forced by
the genuine original rooted class counts and the empty-word constant. -/
theorem election_UEE_ENTIRE_original_ROOTED_count_inverse_WORD_recurrence_HAS_unique_ALL_ORDER_solution
    (candidate : Nat→Nat) (initial : candidate 0=1)
    (step : ∀ n,candidate (n+1)=((finListing (n+1)).elements.map
      (fun k=>electionUEEOriginalRootedUnlabeledNumber k.val*candidate (n-k.val))).sum) :
    ∀ n,candidate n=electionUEEAllChildWordNumber n := by
  intro degree
  induction degree using Nat.strongRecOn with
  | ind degree ih=>
    cases degree with
    | zero=>exact initial.trans election_UEE_ENTIRE_ALL_child_WORD_count_ZERO_degree_IS_ONE.symm
    | succ n=>
      rw [step n,election_UEE_ENTIRE_ALL_ORDER_actual_WORD_inverse_recurrence_and_original_BRANCH_positive_coefficients.2.2.2 n]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      exact congrArg (fun tail=>electionUEEOriginalRootedUnlabeledNumber k.val*tail) (ih (n-k.val) (by omega))

/-- Load-bearing original ordinary sequence counting certificate.
B=xA comes from BOTH original rooted/graded-atom CLASS maps; SEQ comes
from BOTH original branch/ALL-word and full head/tail allocation maps.
The inverse coefficients are uniquely determined at EVERY order. -/
theorem election_UEE_ENTIRE_original_B_EQUALS_xA_and_BRANCH_SEQUENCE_ALL_ORDER_counting_certificate :
    electionUEEOriginalRootedUnlabeledNumber 0=1 ∧ electionUEEActualGradedChildNumber 0=0 ∧
    (∀ n,electionUEEActualGradedChildNumber (n+1)=electionUEEOriginalRootedUnlabeledNumber n) ∧
    electionUEEOriginalBranchUnlabeledNumber 0=0 ∧ electionUEEAllChildWordNumber 0=1 ∧
    (∀ n,electionUEEAllChildWordNumber (n+1)=electionUEEOriginalBranchUnlabeledNumber (n+1)) ∧
    (∀ n,electionUEEOriginalBranchUnlabeledNumber (n+1)=
      ((finListing (n+1)).elements.map (fun k=>electionUEEActualGradedChildNumber (k.val+1)*electionUEEAllChildWordNumber (n-k.val))).sum) ∧
    ∀ (candidate : Nat→Nat),candidate 0=1→
      (∀ n,candidate (n+1)=((finListing (n+1)).elements.map
        (fun k=>electionUEEOriginalRootedUnlabeledNumber k.val*candidate (n-k.val))).sum)→
      ∀ n,candidate n=electionUEEAllChildWordNumber n :=
  ⟨election_UEE_ENTIRE_original_ROOTED_unlabeled_ZERO_private_count_IS_ONE,
    election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO,
    election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA,
    election_UEE_ENTIRE_original_BRANCH_and_NONEMPTY_WORD_zero_degree_counts_ARE_ZERO.1,
    election_UEE_ENTIRE_ALL_child_WORD_count_ZERO_degree_IS_ONE,
    election_UEE_ENTIRE_positive_ALL_WORD_count_IS_original_UNLABELED_BRANCH_count,
    election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_actual_graded_HEAD_TIMES_remaining_WORD_convolution,
    election_UEE_ENTIRE_original_ROOTED_count_inverse_WORD_recurrence_HAS_unique_ALL_ORDER_solution⟩

end

section
open Classical

abbrev ElectionUEEBranchClassWord := {word : List ElectionUEERootedChildClass//word≠[]}

/-- An independent finite family of branch classes. Index bijections
forget ordering while retaining EVERY multiplicity; no graph is stored. -/
structure ElectionUEEFiniteBranchWordFamily : Type 1 where
  slots : Type
  indices : FiniteListing slots
  words : slots→ElectionUEEBranchClassWord

/-- Genuine finite multisets are finite indexed families modulo ALL
index bijections preserving each complete branch word. -/
def electionUEEBranchWordFamilySetoid : Setoid ElectionUEEFiniteBranchWordFamily where
  r first second:=∃ labels : LabelIso first.slots second.slots,∀ i,first.words i=second.words (labels.forward i)
  iseqv:=⟨(fun first=>⟨⟨id,id,fun _=>rfl,fun _=>rfl⟩,fun _=>rfl⟩),
    (by
      rintro first second ⟨labels,words⟩
      refine ⟨labels.symm,?_⟩
      intro j
      exact (congrArg second.words (labels.right_inverse j)).symm.trans (words (labels.backward j)).symm),
    (by
      rintro first second third ⟨left,lwords⟩ ⟨right,rwords⟩
      exact ⟨left.trans right,fun i=>(lwords i).trans (rwords (left.forward i))⟩)⟩

abbrev ElectionUEEBranchClassMultiset := Quotient electionUEEBranchWordFamilySetoid

noncomputable def electionUEEBranchWordFamilyWeight (family : ElectionUEEFiniteBranchWordFamily) : Nat :=
  (family.indices.elements.map (fun i=>((family.words i).val.map electionUEERootedChildClassWeight).sum)).sum

theorem election_UEE_ENTIRE_independent_BRANCH_family_weight_preserved_BY_multiset_ISOMORPHISM
    (first second : ElectionUEEFiniteBranchWordFamily) (related : electionUEEBranchWordFamilySetoid.r first second) :
    electionUEEBranchWordFamilyWeight first=electionUEEBranchWordFamilyWeight second := by
  obtain ⟨labels,words⟩:=related
  exact weighted_sum_relabel first.indices second.indices labels _ _
    (fun i=>congrArg (fun word : ElectionUEEBranchClassWord=>(word.val.map electionUEERootedChildClassWeight).sum) (words i))

noncomputable def electionUEEBranchClassMultisetWeight : ElectionUEEBranchClassMultiset→Nat :=
  Quotient.lift electionUEEBranchWordFamilyWeight election_UEE_ENTIRE_independent_BRANCH_family_weight_preserved_BY_multiset_ISOMORPHISM

/-- The multiset entries are the actual independent nonempty branch
class words on EVERY complete root-deleted component stock. -/
noncomputable def electionUEERootedSetBranchWordFamily {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEOriginalRootedSetSequenceSource vertices) : ElectionUEEFiniteBranchWordFamily where
  slots:=Quotient source.fst
  indices:=quotientListing vertices source.fst
  words C:=⟨electionUEESequenceClassWord
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
    (electionAVRootPartitionCellRoot source.fst C) (source.snd C),
    (election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_is_NONEMPTY_with_POSITIVE_weights _ _ (source.snd C)).1⟩

/-- Arbitrary whole rooted graph isomorphism DERIVES an index
bijection preserving EVERY independent branch word, with multiplicity. -/
theorem election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_DERIVES_independent_BRANCH_MULTISET_equality
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (isomorphic : ∃ iso : GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val,iso.forward (Sum.inl ())=Sum.inl ()) :
    electionUEEBranchWordFamilySetoid.r (electionUEERootedSetBranchWordFamily vertices first) (electionUEERootedSetBranchWordFamily targets second) := by
  obtain ⟨labels,compatible⟩:=(election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
    vertices targets first second).mp isomorphic
  refine ⟨electionUEERootPartitionBlockLabels first.fst second.fst labels compatible.partition,?_⟩
  intro C
  apply Subtype.ext
  exact election_UEE_ENTIRE_independent_SEQUENCE_isomorphism_preserves_ENTIRE_weighted_CHILD_CLASS_word
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst C))
    (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst
      ((electionUEERootPartitionBlockLabels first.fst second.fst labels compatible.partition).forward C)))
    _ _ _ _ _ (compatible.children C)

/-- Express a complete root-preserving cell isomorphism in the literal
root-plus-private-cell coordinates, without changing its graph. -/
def electionUEERootPartitionBranchSumIso {U W : Type} {first : Setoid U} {second : Setoid W}
    {C : Quotient first} {D : Quotient second}
    {E : {v : Sum Unit U//electionAVRootPartitionCell first C v}→{v : Sum Unit U//electionAVRootPartitionCell first C v}→Prop}
    {F : {w : Sum Unit W//electionAVRootPartitionCell second D w}→{w : Sum Unit W//electionAVRootPartitionCell second D w}→Prop}
    (iso : GraphIso E F) :
    GraphIso (transportedRelation (electionAVRootPartitionCellSplitLabels first C) E)
      (transportedRelation (electionAVRootPartitionCellSplitLabels second D) F) :=
  ((transportedRelationIso (electionAVRootPartitionCellSplitLabels first C) E).symm.trans iso).trans
    (transportedRelationIso (electionAVRootPartitionCellSplitLabels second D) F)

theorem election_UEE_ENTIRE_rooted_CELL_SUM_isomorphism_preserves_original_ROOT
    {U W : Type} {first : Setoid U} {second : Setoid W} {C : Quotient first} {D : Quotient second}
    {E : {v : Sum Unit U//electionAVRootPartitionCell first C v}→{v : Sum Unit U//electionAVRootPartitionCell first C v}→Prop}
    {F : {w : Sum Unit W//electionAVRootPartitionCell second D w}→{w : Sum Unit W//electionAVRootPartitionCell second D w}→Prop}
    (iso : GraphIso E F) (root : iso.forward (electionAVRootPartitionCellRoot first C)=electionAVRootPartitionCellRoot second D) :
    (electionUEERootPartitionBranchSumIso iso).forward (Sum.inl ())=Sum.inl () :=
  congrArg (electionAVRootPartitionCellSplitLabels second D).forward root

noncomputable def electionUEERootPartitionBranchPrivateLabels
    {U W : Type} {first : Setoid U} {second : Setoid W} {C : Quotient first} {D : Quotient second}
    {E : {v : Sum Unit U//electionAVRootPartitionCell first C v}→{v : Sum Unit U//electionAVRootPartitionCell first C v}→Prop}
    {F : {w : Sum Unit W//electionAVRootPartitionCell second D w}→{w : Sum Unit W//electionAVRootPartitionCell second D w}→Prop}
    (iso : GraphIso E F) (root : iso.forward (electionAVRootPartitionCellRoot first C)=electionAVRootPartitionCellRoot second D) :
    LabelIso (PartitionBlock first C) (PartitionBlock second D) :=
  electionUEERootedIsoPrivateLabels (electionUEERootPartitionBranchSumIso iso)
    (election_UEE_ENTIRE_rooted_CELL_SUM_isomorphism_preserves_original_ROOT iso root)

/-- Recover the complete actual cell map from its private restriction,
including the common parent and EVERY original physical private label. -/
theorem election_UEE_ENTIRE_private_CELL_LABELS_recover_ENTIRE_original_rooted_CELL_isomorphism
    {U W : Type} {first : Setoid U} {second : Setoid W} {C : Quotient first} {D : Quotient second}
    {E : {v : Sum Unit U//electionAVRootPartitionCell first C v}→{v : Sum Unit U//electionAVRootPartitionCell first C v}→Prop}
    {F : {w : Sum Unit W//electionAVRootPartitionCell second D w}→{w : Sum Unit W//electionAVRootPartitionCell second D w}→Prop}
    (iso : GraphIso E F) (root : iso.forward (electionAVRootPartitionCellRoot first C)=electionAVRootPartitionCellRoot second D)
    (a : {v : Sum Unit U//electionAVRootPartitionCell first C v}) :
    (electionUEERootedPrivateLabels (electionUEERootPartitionBranchPrivateLabels iso root)).forward
      ((electionAVRootPartitionCellSplitLabels first C).forward a)=
      (electionAVRootPartitionCellSplitLabels second D).forward (iso.forward a) := by
  have actual:=election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX
    (electionUEERootPartitionBranchSumIso iso)
    (election_UEE_ENTIRE_rooted_CELL_SUM_isomorphism_preserves_original_ROOT iso root)
    ((electionAVRootPartitionCellSplitLabels first C).forward a)
  exact actual.trans (congrArg (fun b=>(electionAVRootPartitionCellSplitLabels second D).forward (iso.forward b))
    ((electionAVRootPartitionCellSplitLabels first C).left_inverse a))

noncomputable def electionUEERootedSetCompiledBranch {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEOriginalRootedSetSequenceSource vertices) (C : Quotient source.fst) :
    ElectionUEEOriginalRootBranchGraph {v : Sum Unit U//electionAVRootPartitionCell source.fst C v}
      (electionAVRootPartitionCellRoot source.fst C) :=
  (electionUEEOriginalBranchSequenceLabels
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
    (electionAVRootPartitionCellRoot source.fst C)).backward (source.snd C)

/-- Actual branch graph isomorphisms for EVERY multiset-matched cell. -/
structure ElectionUEESetBranchIsomorphisms {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst)) where
  graphs : ∀ C,GraphIso (electionUEERootedSetCompiledBranch vertices first C).val
    (electionUEERootedSetCompiledBranch targets second (blocks.forward C)).val
  roots : ∀ C,(graphs C).forward (electionAVRootPartitionCellRoot first.fst C)=
    electionAVRootPartitionCellRoot second.fst (blocks.forward C)

/-- Equal independent branch families supply the complete actual
root-preserving branch graph maps, without a global graph premise. -/
theorem election_UEE_ENTIRE_BRANCH_MULTISET_isomorphism_supplies_ALL_actual_ROOTED_BRANCH_isomorphisms
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (related : electionUEEBranchWordFamilySetoid.r (electionUEERootedSetBranchWordFamily vertices first)
      (electionUEERootedSetBranchWordFamily targets second)) :
    ∃ blocks : LabelIso (Quotient first.fst) (Quotient second.fst),Nonempty (ElectionUEESetBranchIsomorphisms vertices targets first second blocks) := by
  obtain ⟨blocks,words⟩:=related
  have graphs:∀ C,∃ iso : GraphIso (electionUEERootedSetCompiledBranch vertices first C).val
      (electionUEERootedSetCompiledBranch targets second (blocks.forward C)).val,
      iso.forward (electionAVRootPartitionCellRoot first.fst C)=electionAVRootPartitionCellRoot second.fst (blocks.forward C):=by
    intro C
    exact (election_UEE_ENTIRE_original_BRANCH_GRAPH_isomorphism_IFF_equal_independent_weighted_CHILD_CLASS_words
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst C))
      (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst (blocks.forward C)))
      _ _ (first.snd C) (second.snd (blocks.forward C))).mpr (congrArg Subtype.val (words C))
  exact ⟨blocks,⟨{graphs:=fun C=>Classical.choose (graphs C),roots:=fun C=>Classical.choose_spec (graphs C)}⟩⟩

/-- One global private label bijection agrees with ALL supplied branch
isomorphisms, including their shared parent and entire physical cells. -/
structure ElectionUEESetPhysicalGluing {U W : Type} {vertices : FiniteListing U} {targets : FiniteListing W}
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (children : ElectionUEESetBranchIsomorphisms vertices targets first second blocks) where
  labels : LabelIso U W
  cells : ∀ (C : Quotient first.fst) (a : {v : Sum Unit U//electionAVRootPartitionCell first.fst C v}),
    (electionUEERootedPrivateLabels labels).forward a.val=((children.graphs C).forward a).val

/-- Construct BOTH physical private maps from ALL independent component
bijections and root-preserving branch graph isomorphisms. -/
noncomputable def electionUEESetGluePhysicalLabels
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (children : ElectionUEESetBranchIsomorphisms vertices targets first second blocks) :
    ElectionUEESetPhysicalGluing first second blocks children := by
  let leftFibre:=fun C=>PartitionBlock first.fst C
  let rightFibre:=fun D=>PartitionBlock second.fst D
  let localLabels:=fun C=>electionUEERootPartitionBranchPrivateLabels (children.graphs C) (children.roots C)
  let leftCoordinates:=tagFiberCoordinates (Quotient.mk first.fst)
  let rightCoordinates:=tagFiberCoordinates (Quotient.mk second.fst)
  let fiberMap:=sigmaFiberwiseLabels leftFibre (fun C=>rightFibre (blocks.forward C)) localLabels
  let reindex:=dependentSigmaReindexLabels blocks rightFibre
  let labels:=leftCoordinates.trans (fiberMap.trans (reindex.trans rightCoordinates.symm))
  have privateMap:∀ (C : Quotient first.fst) (u : PartitionBlock first.fst C),
      labels.forward u.val=((localLabels C).forward u).val:=by
    intro C u
    have coordinate:leftCoordinates.forward u.val=⟨C,u⟩:=leftCoordinates.right_inverse ⟨C,u⟩
    change rightCoordinates.backward (reindex.forward (fiberMap.forward (leftCoordinates.forward u.val)))=_
    rw [coordinate]
    rfl
  refine ⟨labels,?_⟩
  intro C a
  rcases a with ⟨v,member⟩
  cases v with
  | inl p=>
    cases p
    exact (congrArg Subtype.val (children.roots C)).symm
  | inr u=>
    let split:=electionAVRootPartitionCellSplitLabels second.fst (blocks.forward C)
    let original : {v : Sum Unit U//electionAVRootPartitionCell first.fst C v}:=⟨Sum.inr u,member⟩
    have localMap:=election_UEE_ENTIRE_private_CELL_LABELS_recover_ENTIRE_original_rooted_CELL_isomorphism
      (children.graphs C) (children.roots C) original
    have carried:=congrArg (fun x=>(split.backward x).val) localMap
    have recovered:=carried.trans (congrArg Subtype.val (split.left_inverse ((children.graphs C).forward original)))
    change Sum.inr ((localLabels C).forward ⟨u,member⟩).val=((children.graphs C).forward original).val at recovered
    exact (congrArg Sum.inr (privateMap C ⟨u,member⟩)).trans recovered

/-- The whole physical gluing preserves EVERY original root/cell arc
in BOTH directions, through the actual literal branch-union compiler. -/
theorem election_UEE_ENTIRE_actual_SET_PHYSICAL_gluing_IS_WHOLE_original_ROOTED_graph_ISOMORPHISM
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (children : ElectionUEESetBranchIsomorphisms vertices targets first second blocks)
    (physical : ElectionUEESetPhysicalGluing first second blocks children) :
    ∃ iso : GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val,iso.forward (Sum.inl ())=Sum.inl () := by
  let labels:=electionUEERootedPrivateLabels physical.labels
  refine ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩,rfl⟩
  intro a b
  constructor
  · intro edge
    obtain ⟨C,ha,hb,localEdge⟩:=(election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first a b).mp edge
    have actual:((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((children.graphs C).forward ⟨a,ha⟩).val ((children.graphs C).forward ⟨b,hb⟩).val:=
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION targets second _ _).mpr
        ⟨blocks.forward C,((children.graphs C).forward ⟨a,ha⟩).property,((children.graphs C).forward ⟨b,hb⟩).property,
          ((children.graphs C).edge_iff ⟨a,ha⟩ ⟨b,hb⟩).mp localEdge⟩
    change ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
      ((electionUEERootedPrivateLabels physical.labels).forward a) ((electionUEERootedPrivateLabels physical.labels).forward b)
    rw [physical.cells C ⟨a,ha⟩,physical.cells C ⟨b,hb⟩]
    exact actual
  · intro edge
    obtain ⟨D,ha,hb,localEdge⟩:=(election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION targets second _ _).mp edge
    obtain ⟨C,rfl⟩ : ∃ C,blocks.forward C=D:=⟨blocks.backward D,blocks.right_inverse D⟩
    let x : {v : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) v}:=⟨labels.forward a,ha⟩
    let y : {v : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) v}:=⟨labels.forward b,hb⟩
    have old:((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
        ((children.graphs C).backward x).val ((children.graphs C).backward y).val:=
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first _ _).mpr
        ⟨C,((children.graphs C).backward x).property,((children.graphs C).backward y).property,
          ((children.graphs C).symm.edge_iff x y).mp localEdge⟩
    have firstValue:((children.graphs C).backward x).val=a:=label_iso_injective labels
      ((physical.cells C ((children.graphs C).backward x)).trans (congrArg Subtype.val ((children.graphs C).right_inverse x)))
    have secondValue:((children.graphs C).backward y).val=b:=label_iso_injective labels
      ((physical.cells C ((children.graphs C).backward y)).trans (congrArg Subtype.val ((children.graphs C).right_inverse y)))
    simpa only [firstValue,secondValue] using old

/-- COMPLETE whole original rooted graph isomorphism IFF independent
multiset equality, with EVERY branch and its multiplicity retained. -/
theorem election_UEE_ENTIRE_original_ROOTED_GRAPH_isomorphism_IFF_independent_BRANCH_MULTISET_equality
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets) :
    (∃ iso : GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val,iso.forward (Sum.inl ())=Sum.inl ()) ↔
    Quotient.mk electionUEEBranchWordFamilySetoid (electionUEERootedSetBranchWordFamily vertices first)=
      Quotient.mk electionUEEBranchWordFamilySetoid (electionUEERootedSetBranchWordFamily targets second) := by
  constructor
  · intro isomorphic
    exact Quotient.sound (election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_DERIVES_independent_BRANCH_MULTISET_equality
      vertices targets first second isomorphic)
  · intro same
    obtain ⟨blocks,⟨children⟩⟩:=election_UEE_ENTIRE_BRANCH_MULTISET_isomorphism_supplies_ALL_actual_ROOTED_BRANCH_isomorphisms
      vertices targets first second (Quotient.exact same)
    exact election_UEE_ENTIRE_actual_SET_PHYSICAL_gluing_IS_WHOLE_original_ROOTED_graph_ISOMORPHISM
      vertices targets first second blocks children (electionUEESetGluePhysicalLabels vertices targets first second blocks children)

/-- The multiset weights account for EVERY original private vertex,
exactly once. The shared parent contributes to no private cell weight. -/
theorem election_UEE_ENTIRE_independent_ROOTED_SET_branch_MULTISET_weight_IS_ENTIRE_original_PRIVATE_population
    {U : Type} (vertices : FiniteListing U) (source : ElectionUEEOriginalRootedSetSequenceSource vertices) :
    electionUEEBranchWordFamilyWeight (electionUEERootedSetBranchWordFamily vertices source)=vertices.elements.length := by
  let components:=quotientListing vertices source.fst
  let privateListing:=fun C=>subtypeListing vertices (fun u=>Quotient.mk source.fst u=C)
  have sizes:∀ C : Quotient source.fst,
      (((electionUEERootedSetBranchWordFamily vertices source).words C).val.map electionUEERootedChildClassWeight).sum=
        (privateListing C).elements.length:=by
    intro C
    have weight:=election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_total_WEIGHT_IS_ENTIRE_original_private_POPULATION
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
      (electionAVRootPartitionCellRoot source.fst C) (source.snd C)
    let split:=electionAVRootPartitionCellSplitLabels source.fst C
    have population:=bijection_listing_length
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
      (sumListing unitListing (privateListing C)) split.forward split.backward split.left_inverse split.right_inverse
    have privateSize:(sumListing unitListing (privateListing C)).elements.length=1+(privateListing C).elements.length:=by
      change (unitListing.elements.map Sum.inl++(privateListing C).elements.map Sum.inr).length=_
      simp only [List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil]
    change (((electionUEERootedSetBranchWordFamily vertices source).words C).val.map electionUEERootedChildClassWeight).sum+1=_ at weight
    exact Nat.add_right_cancel (weight.trans ((population.trans privateSize).trans (Nat.add_comm 1 _)))
  let all:=sigmaListing components privateListing
  let coordinates:=tagFiberCoordinates (Quotient.mk source.fst)
  have population:=bijection_listing_length vertices all coordinates.forward coordinates.backward coordinates.left_inverse coordinates.right_inverse
  have parts:=listSigma_length components.elements (fun C=>(privateListing C).elements)
  change all.elements.length=_ at parts
  change (components.elements.map (fun C=>(((electionUEERootedSetBranchWordFamily vertices source).words C).val.map electionUEERootedChildClassWeight).sum)).sum=_
  exact (congrArg List.sum (List.map_congr_left (fun C _=>sizes C))).trans (parts.symm.trans population.symm)

noncomputable def electionUEEOriginalRootedBranchMultiset {U : Type} (vertices : FiniteListing U)
    (graph : ElectionUEEOriginalRootedGraph U) : ElectionUEEBranchClassMultiset :=
  Quotient.mk _ (electionUEERootedSetBranchWordFamily vertices ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward graph))

/-- Complete multiset invariant for ALL direct original rooted graphs,
without a source, branch grammar or component partition premise. -/
theorem election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_isomorphism_IFF_actual_BRANCH_MULTISET_equality
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W) :
    (∃ iso : GraphIso first.val second.val,iso.forward (Sum.inl ())=Sum.inl ()) ↔
      electionUEEOriginalRootedBranchMultiset vertices first=electionUEEOriginalRootedBranchMultiset targets second := by
  constructor
  · intro isomorphic
    have compatible:=(election_UEE_ENTIRE_ALL_original_rooted_GRAPH_isomorphisms_IFF_extracted_independent_SET_SEQUENCE_isomorphisms
      vertices targets first second).mp isomorphic
    have compiled:=(election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
      vertices targets _ _).mpr compatible
    exact (election_UEE_ENTIRE_original_ROOTED_GRAPH_isomorphism_IFF_independent_BRANCH_MULTISET_equality
      vertices targets _ _).mp compiled
  · intro same
    have compiled:=(election_UEE_ENTIRE_original_ROOTED_GRAPH_isomorphism_IFF_independent_BRANCH_MULTISET_equality
      vertices targets ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward first)
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).forward second)).mpr same
    have compatible:=(election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
      vertices targets _ _).mp compiled
    exact (election_UEE_ENTIRE_ALL_original_rooted_GRAPH_isomorphisms_IFF_extracted_independent_SET_SEQUENCE_isomorphisms
      vertices targets first second).mpr compatible

theorem election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_branch_MULTISET_weight_IS_EXACT_original_PRIVATE_population
    {U : Type} (vertices : FiniteListing U) (graph : ElectionUEEOriginalRootedGraph U) :
    electionUEEBranchClassMultisetWeight (electionUEEOriginalRootedBranchMultiset vertices graph)=vertices.elements.length :=
  election_UEE_ENTIRE_independent_ROOTED_SET_branch_MULTISET_weight_IS_ENTIRE_original_PRIVATE_population vertices
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward graph)

/-- Complete original rooted graph-class code into ALL weighted
multisets. Its domain contains no decomposition or chosen graph grammar. -/
noncomputable def electionUEEOriginalRootedMultisetCode {U : Type} (vertices : FiniteListing U) :
    Quotient (electionUEEOriginalRootedIsomorphismSetoid U)→
      {multiset : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight multiset=vertices.elements.length} :=
  Quotient.lift (fun graph=>⟨electionUEEOriginalRootedBranchMultiset vertices graph,
    election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_branch_MULTISET_weight_IS_EXACT_original_PRIVATE_population vertices graph⟩) (by
      intro first second related
      apply Subtype.ext
      exact (election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_isomorphism_IFF_actual_BRANCH_MULTISET_equality
        vertices vertices first second).mp related)

theorem election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_INJECTIVE
    {U : Type} (vertices : FiniteListing U) (first second : Quotient (electionUEEOriginalRootedIsomorphismSetoid U))
    (same : electionUEEOriginalRootedMultisetCode vertices first=electionUEEOriginalRootedMultisetCode vertices second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      exact (election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_isomorphism_IFF_actual_BRANCH_MULTISET_equality
        vertices vertices first second).mpr (congrArg Subtype.val same)

noncomputable def electionUEEBranchFamilyPrivateSize (family : ElectionUEEFiniteBranchWordFamily) (i : family.slots) : Nat :=
  ((family.words i).val.map electionUEERootedChildClassWeight).sum

theorem election_UEE_ENTIRE_EVERY_independent_BRANCH_family_slot_has_POSITIVE_actual_PRIVATE_size
    (family : ElectionUEEFiniteBranchWordFamily) (i : family.slots) : 0<electionUEEBranchFamilyPrivateSize family i := by
  have nonzero:electionUEEBranchFamilyPrivateSize family i≠0:=fun zero=>(family.words i).property
    ((election_UEE_ENTIRE_actual_child_CLASS_WORD_has_ZERO_weight_IFF_EMPTY (family.words i).val).mp zero)
  omega

abbrev ElectionUEEBranchFamilyPrivateStock (family : ElectionUEEFiniteBranchWordFamily) :=
  Sigma (fun i : family.slots=>Fin (electionUEEBranchFamilyPrivateSize family i))

noncomputable def electionUEEBranchFamilyPrivateListing (family : ElectionUEEFiniteBranchWordFamily) :
    FiniteListing (ElectionUEEBranchFamilyPrivateStock family) :=
  sigmaListing family.indices (fun i=>finListing (electionUEEBranchFamilyPrivateSize family i))

/-- The source partition is independently allocated by its ACTUAL
family index, retaining every private vertex and every multiplicity. -/
def electionUEEBranchFamilyPartition (family : ElectionUEEFiniteBranchWordFamily) :
    Setoid (ElectionUEEBranchFamilyPrivateStock family) where
  r a b:=a.fst=b.fst
  iseqv:=⟨fun _=>rfl,Eq.symm,Eq.trans⟩

noncomputable def electionUEEBranchFamilyBlockLabels (family : ElectionUEEFiniteBranchWordFamily) :
    LabelIso family.slots (Quotient (electionUEEBranchFamilyPartition family)) where
  forward i:=Quotient.mk _ ⟨i,⟨0,election_UEE_ENTIRE_EVERY_independent_BRANCH_family_slot_has_POSITIVE_actual_PRIVATE_size family i⟩⟩
  backward:=Quotient.lift Sigma.fst (fun _ _ same=>same)
  left_inverse _:=rfl
  right_inverse C:=by
    induction C using Quotient.inductionOn with
    | h point=>exact Quotient.sound rfl

/-- Every allocated private component is its ENTIRE supplied ordinal
stock; both maps are proved on the actual original private labels. -/
noncomputable def electionUEEBranchFamilyBlockPrivateLabels (family : ElectionUEEFiniteBranchWordFamily)
    (C : Quotient (electionUEEBranchFamilyPartition family)) :
    LabelIso (PartitionBlock (electionUEEBranchFamilyPartition family) C)
      (Fin (electionUEEBranchFamilyPrivateSize family ((electionUEEBranchFamilyBlockLabels family).backward C))) := by
  let blocks:=electionUEEBranchFamilyBlockLabels family
  let index:=blocks.backward C
  have represents:∀ a : PartitionBlock (electionUEEBranchFamilyPartition family) C,
      ∃ x : Fin (electionUEEBranchFamilyPrivateSize family index),(⟨index,x⟩ : ElectionUEEBranchFamilyPrivateStock family)=a.val:=by
    intro a
    have tag:a.val.fst=index:=congrArg blocks.backward a.property
    have stock:∀ (v : ElectionUEEBranchFamilyPrivateStock family) (i : family.slots),v.fst=i→
        ∃ x : Fin (electionUEEBranchFamilyPrivateSize family i),(⟨i,x⟩ : ElectionUEEBranchFamilyPrivateStock family)=v:=by
      intro v i same
      cases v with
      | mk j x=>cases same;exact ⟨x,rfl⟩
    exact stock a.val index tag
  let forward:=fun a=>Classical.choose (represents a)
  have member:∀ x : Fin (electionUEEBranchFamilyPrivateSize family index),
      Quotient.mk (electionUEEBranchFamilyPartition family) (⟨index,x⟩ : ElectionUEEBranchFamilyPrivateStock family)=C:=by
    intro x
    have same:Quotient.mk (electionUEEBranchFamilyPartition family) (⟨index,x⟩ : ElectionUEEBranchFamilyPrivateStock family)=blocks.forward index:=Quotient.sound rfl
    exact same.trans (blocks.right_inverse C)
  let backward:=fun x=>(⟨⟨index,x⟩,member x⟩ : PartitionBlock (electionUEEBranchFamilyPartition family) C)
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    exact Subtype.ext (Classical.choose_spec (represents a))
  · intro x
    have same:=Classical.choose_spec (represents (backward x))
    have injective:∀ (a b : Fin (electionUEEBranchFamilyPrivateSize family index)),
        (⟨index,a⟩ : ElectionUEEBranchFamilyPrivateStock family)=⟨index,b⟩→a=b:=by
      intro a b same
      cases same
      rfl
    exact injective _ _ same

noncomputable def electionUEEBranchFamilyCellLabels (family : ElectionUEEFiniteBranchWordFamily)
    (C : Quotient (electionUEEBranchFamilyPartition family)) :
    LabelIso {v : Sum Unit (ElectionUEEBranchFamilyPrivateStock family)//electionAVRootPartitionCell (electionUEEBranchFamilyPartition family) C v}
      (Sum Unit (Fin (electionUEEBranchFamilyPrivateSize family ((electionUEEBranchFamilyBlockLabels family).backward C)))) :=
  (electionAVRootPartitionCellSplitLabels (electionUEEBranchFamilyPartition family) C).trans
    (electionUEERootedPrivateLabels (electionUEEBranchFamilyBlockPrivateLabels family C))

/-- Each supplied nonempty branch word has a genuine original graph
on its actual root-plus-private size; no target SET graph is assumed. -/
theorem election_UEE_ENTIRE_independent_BRANCH_family_slot_has_original_CANONICAL_graph
    (family : ElectionUEEFiniteBranchWordFamily) (i : family.slots) :
    ∃ graph : ElectionUEEOriginalRootBranchGraph (Sum Unit (Fin (electionUEEBranchFamilyPrivateSize family i))) (Sum.inl ()),
      electionUEEOriginalBranchClassWord (sumListing unitListing (finListing (electionUEEBranchFamilyPrivateSize family i)))
        (Sum.inl ()) graph=(family.words i).val := by
  apply election_UEE_ENTIRE_EVERY_weight_valid_CLASS_WORD_realized_BY_original_BRANCH_on_SAME_physical_STOCK
    (sumListing unitListing (finListing (electionUEEBranchFamilyPrivateSize family i))) (Sum.inl ()) (family.words i).val (family.words i).property
  simp only [sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
  change electionUEEBranchFamilyPrivateSize family i+1=1+electionUEEBranchFamilyPrivateSize family i
  omega

noncomputable def electionUEEBranchFamilyCanonicalGraph (family : ElectionUEEFiniteBranchWordFamily) (i : family.slots) :
    ElectionUEEOriginalRootBranchGraph (Sum Unit (Fin (electionUEEBranchFamilyPrivateSize family i))) (Sum.inl ()) :=
  Classical.choose (election_UEE_ENTIRE_independent_BRANCH_family_slot_has_original_CANONICAL_graph family i)

noncomputable def electionUEEBranchFamilyPhysicalGraph (family : ElectionUEEFiniteBranchWordFamily)
    (C : Quotient (electionUEEBranchFamilyPartition family)) :
    ElectionUEEOriginalRootBranchGraph
      {v : Sum Unit (ElectionUEEBranchFamilyPrivateStock family)//electionAVRootPartitionCell (electionUEEBranchFamilyPartition family) C v}
      (electionAVRootPartitionCellRoot (electionUEEBranchFamilyPartition family) C) :=
  electionUEEOriginalBranchRelabel
    (sumListing unitListing (finListing (electionUEEBranchFamilyPrivateSize family ((electionUEEBranchFamilyBlockLabels family).backward C))))
    (subtypeListing (sumListing unitListing (electionUEEBranchFamilyPrivateListing family))
      (electionAVRootPartitionCell (electionUEEBranchFamilyPartition family) C))
    (Sum.inl ()) (electionAVRootPartitionCellRoot (electionUEEBranchFamilyPartition family) C)
    (electionUEEBranchFamilyCellLabels family C).symm rfl
    (electionUEEBranchFamilyCanonicalGraph family ((electionUEEBranchFamilyBlockLabels family).backward C))

/-- Independent physical SET source made from EVERY supplied family
slot and complete original branch graph, with its actual shared parent. -/
noncomputable def electionUEEBranchFamilySetSource (family : ElectionUEEFiniteBranchWordFamily) :
    ElectionUEEOriginalRootedSetSequenceSource (electionUEEBranchFamilyPrivateListing family) :=
  ⟨electionUEEBranchFamilyPartition family,fun C=>(electionUEEOriginalBranchSequenceLabels
    (subtypeListing (sumListing unitListing (electionUEEBranchFamilyPrivateListing family))
      (electionAVRootPartitionCell (electionUEEBranchFamilyPartition family) C))
    (electionAVRootPartitionCellRoot (electionUEEBranchFamilyPartition family) C)).forward (electionUEEBranchFamilyPhysicalGraph family C)⟩

/-- The independently realized SET retains EVERY supplied branch word
at its matched actual component, with no multiplicity or carrier loss. -/
theorem election_UEE_ENTIRE_independent_BRANCH_family_SET_compiler_retains_EVERY_supplied_WORD
    (family : ElectionUEEFiniteBranchWordFamily) (C : Quotient (electionUEEBranchFamilyPartition family)) :
    ((electionUEERootedSetBranchWordFamily (electionUEEBranchFamilyPrivateListing family)
      (electionUEEBranchFamilySetSource family)).words C).val=
      (family.words ((electionUEEBranchFamilyBlockLabels family).backward C)).val := by
  let i:=(electionUEEBranchFamilyBlockLabels family).backward C
  let source:=sumListing unitListing (finListing (electionUEEBranchFamilyPrivateSize family i))
  let target:=subtypeListing (sumListing unitListing (electionUEEBranchFamilyPrivateListing family))
    (electionAVRootPartitionCell (electionUEEBranchFamilyPartition family) C)
  let root:=electionAVRootPartitionCellRoot (electionUEEBranchFamilyPartition family) C
  let labels:=(electionUEEBranchFamilyCellLabels family C).symm
  let original:=electionUEEBranchFamilyCanonicalGraph family i
  let result:=electionUEEBranchFamilyPhysicalGraph family C
  let iso:GraphIso original.val result.val:=transportedRelationIso labels original.val
  have words:=(election_UEE_ENTIRE_ALL_original_BRANCH_graph_ISOMORPHISM_IFF_actual_weighted_CHILD_CLASS_WORD_equality
    source target (Sum.inl ()) root original result).mp ⟨iso,rfl⟩
  change electionUEEOriginalBranchClassWord target root result=(family.words i).val
  exact words.symm.trans (Classical.choose_spec (election_UEE_ENTIRE_independent_BRANCH_family_slot_has_original_CANONICAL_graph family i))

theorem election_UEE_ENTIRE_independent_BRANCH_family_SET_compiler_recovers_ENTIRE_supplied_MULTISET
    (family : ElectionUEEFiniteBranchWordFamily) :
    electionUEEBranchWordFamilySetoid.r
      (electionUEERootedSetBranchWordFamily (electionUEEBranchFamilyPrivateListing family) (electionUEEBranchFamilySetSource family)) family := by
  refine ⟨(electionUEEBranchFamilyBlockLabels family).symm,?_⟩
  intro C
  exact Subtype.ext (election_UEE_ENTIRE_independent_BRANCH_family_SET_compiler_retains_EVERY_supplied_WORD family C)

/-- EVERY independently supplied finite branch multiset has a genuine
original rooted UEE graph realization, including the EMPTY family. -/
theorem election_UEE_ENTIRE_EVERY_independent_BRANCH_MULTISET_has_original_ROOTED_GRAPH_realization
    (family : ElectionUEEFiniteBranchWordFamily) :
    ∃ (U : Type) (vertices : FiniteListing U) (graph : ElectionUEEOriginalRootedGraph U),
      electionUEEOriginalRootedBranchMultiset vertices graph=Quotient.mk electionUEEBranchWordFamilySetoid family := by
  let vertices:=electionUEEBranchFamilyPrivateListing family
  let source:=electionUEEBranchFamilySetSource family
  let graph:=(electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source
  refine ⟨ElectionUEEBranchFamilyPrivateStock family,vertices,graph,?_⟩
  have recover:=congrArg (fun data : ElectionUEEOriginalRootedSetSequenceSource vertices=>
    Quotient.mk electionUEEBranchWordFamilySetoid (electionUEERootedSetBranchWordFamily vertices data))
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).right_inverse source)
  exact recover.trans (Quotient.sound (election_UEE_ENTIRE_independent_BRANCH_family_SET_compiler_recovers_ENTIRE_supplied_MULTISET family))

/-- Literal root-fixing relabeling of the DIRECT original UEE graph
stock. No component partition or desired grammar is an extra premise. -/
noncomputable def electionUEEOriginalRootedRelabel {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (labels : LabelIso U W) (graph : ElectionUEEOriginalRootedGraph U) : ElectionUEEOriginalRootedGraph W :=
  ⟨transportedRelation (electionUEERootedPrivateLabels labels) graph.val,
    (fun v=>graph.property.1 ((electionUEERootedPrivateLabels labels).backward v)),
    election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM
      (sumListing unitListing vertices) (sumListing unitListing targets)
      (transportedRelationIso (electionUEERootedPrivateLabels labels) graph.val) graph.property.1 graph.property.2⟩

/-- EVERY weight-valid independent multiset is realized on the SAME
original requested private stock, with the SAME distinguished root. -/
theorem election_UEE_ENTIRE_EVERY_weight_valid_BRANCH_MULTISET_realized_BY_original_ROOTED_GRAPH_on_SAME_stock
    {U : Type} (vertices : FiniteListing U) (multiset : ElectionUEEBranchClassMultiset)
    (weight : electionUEEBranchClassMultisetWeight multiset=vertices.elements.length) :
    ∃ graph : ElectionUEEOriginalRootedGraph U,electionUEEOriginalRootedBranchMultiset vertices graph=multiset := by
  induction multiset using Quotient.inductionOn with
  | h family=>
    obtain ⟨W,stock,original,recovers⟩:=election_UEE_ENTIRE_EVERY_independent_BRANCH_MULTISET_has_original_ROOTED_GRAPH_realization family
    have size:stock.elements.length=vertices.elements.length:=
      (election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_branch_MULTISET_weight_IS_EXACT_original_PRIVATE_population stock original).symm.trans
        ((congrArg electionUEEBranchClassMultisetWeight recovers).trans weight)
    let labels:=equalSizeLabelIso stock vertices size
    let result:=electionUEEOriginalRootedRelabel stock vertices labels original
    let iso:GraphIso original.val result.val:=transportedRelationIso (electionUEERootedPrivateLabels labels) original.val
    have classes:=(election_UEE_ENTIRE_ALL_original_ROOTED_GRAPH_isomorphism_IFF_actual_BRANCH_MULTISET_equality
      stock vertices original result).mp ⟨iso,rfl⟩
    exact ⟨result,classes.symm.trans recovers⟩

theorem election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_SURJECTIVE
    {U : Type} (vertices : FiniteListing U)
    (multiset : {multiset : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight multiset=vertices.elements.length}) :
    ∃ graph : Quotient (electionUEEOriginalRootedIsomorphismSetoid U),electionUEEOriginalRootedMultisetCode vertices graph=multiset := by
  obtain ⟨graph,recovers⟩:=election_UEE_ENTIRE_EVERY_weight_valid_BRANCH_MULTISET_realized_BY_original_ROOTED_GRAPH_on_SAME_stock
    vertices multiset.val multiset.property
  exact ⟨Quotient.mk _ graph,Subtype.ext recovers⟩

/-- BOTH complete original rooted graph-class/ALL independent weighted
multiset maps, with BOTH inverses and no image/realizability restriction. -/
noncomputable def electionUEEOriginalRootedMultisetLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid U))
      {multiset : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight multiset=vertices.elements.length} where
  forward:=electionUEEOriginalRootedMultisetCode vertices
  backward multiset:=Classical.choose (election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_SURJECTIVE vertices multiset)
  left_inverse graph:=election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_INJECTIVE vertices _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_SURJECTIVE vertices
      (electionUEEOriginalRootedMultisetCode vertices graph)))
  right_inverse multiset:=Classical.choose_spec (election_UEE_ENTIRE_original_ROOTED_GRAPH_CLASS_multiset_CODE_IS_SURJECTIVE vertices multiset)

noncomputable def electionUEEIndependentWeightedBranchMultisetListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing {multiset : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight multiset=vertices.elements.length} :=
  listingFromCover ((quotientListing (electionUEEOriginalRootedGraphListing vertices)
    (electionUEEOriginalRootedIsomorphismSetoid U)).elements.map (electionUEEOriginalRootedMultisetLabels vertices).forward) (by
      intro multiset
      exact List.mem_map.mpr ⟨(electionUEEOriginalRootedMultisetLabels vertices).backward multiset,
        (quotientListing (electionUEEOriginalRootedGraphListing vertices) (electionUEEOriginalRootedIsomorphismSetoid U)).complete _,
        (electionUEEOriginalRootedMultisetLabels vertices).right_inverse multiset⟩)

/-- Exact ALL-order original unlabeled rooted count as the count of
ALL independent finite multisets of actual branch words with the full
original private population. The Euler/exp equation remains separate. -/
theorem election_UEE_ENTIRE_ALL_original_UNLABELED_ROOTED_graph_count_IS_ALL_weight_valid_independent_BRANCH_MULTISET_count
    {U : Type} (vertices : FiniteListing U) :
    finiteCardinality ⟨quotientListing (electionUEEOriginalRootedGraphListing vertices) (electionUEEOriginalRootedIsomorphismSetoid U)⟩=
      finiteCardinality ⟨electionUEEIndependentWeightedBranchMultisetListing vertices⟩ := by
  let iso:=electionUEEOriginalRootedMultisetLabels vertices
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- The all-order original rooted A coefficient counts the GENUINE
multiset stock, including degree ZERO and the original singleton. -/
theorem election_UEE_ENTIRE_original_ROOTED_A_coefficient_COUNTS_ALL_independent_weighted_BRANCH_MULTISETS
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      finiteCardinality ⟨electionUEEIndependentWeightedBranchMultisetListing (finListing n)⟩ :=
  election_UEE_ENTIRE_ALL_original_UNLABELED_ROOTED_graph_count_IS_ALL_weight_valid_independent_BRANCH_MULTISET_count (finListing n)

end


section
open Classical

noncomputable def electionUEEBranchClassWordWeight (word : ElectionUEEBranchClassWord) : Nat :=
  (word.val.map electionUEERootedChildClassWeight).sum

theorem election_UEE_ENTIRE_EVERY_branch_CLASS_WORD_has_POSITIVE_weight
    (word : ElectionUEEBranchClassWord) : 0<electionUEEBranchClassWordWeight word := by
  have nonzero:electionUEEBranchClassWordWeight word≠0:=fun zero=>word.property
    ((election_UEE_ENTIRE_actual_child_CLASS_WORD_has_ZERO_weight_IFF_EMPTY word.val).mp zero)
  omega

noncomputable def electionUEEBranchFamilyMultiplicity
    (family : ElectionUEEFiniteBranchWordFamily) (word : ElectionUEEBranchClassWord) : Nat :=
  (tagFiberListing family.indices family.words word).elements.length

theorem election_UEE_ENTIRE_BRANCH_family_isomorphism_IFF_ALL_actual_WORD_multiplicities_equal
    (first second : ElectionUEEFiniteBranchWordFamily) :
    electionUEEBranchWordFamilySetoid.r first second ↔
      ∀ word,electionUEEBranchFamilyMultiplicity first word=electionUEEBranchFamilyMultiplicity second word := by
  constructor
  · rintro ⟨labels,words⟩ word
    exact colored_label_fiber_sizes first.indices second.indices first.words second.words
      ⟨labels,fun i=>(words i).symm⟩ word
  · intro counts
    let labels:=equalColorSizeLabels first.indices second.indices first.words second.words counts
    exact ⟨labels.val,fun i=>(labels.property i).symm⟩

noncomputable def electionUEEBranchMultisetMultiplicity
    (multiset : ElectionUEEBranchClassMultiset) (word : ElectionUEEBranchClassWord) : Nat :=
  Quotient.lift (fun family=>electionUEEBranchFamilyMultiplicity family word)
    (fun first second related=>(election_UEE_ENTIRE_BRANCH_family_isomorphism_IFF_ALL_actual_WORD_multiplicities_equal first second).mp related word) multiset

theorem election_UEE_ENTIRE_BRANCH_MULTISET_equality_IFF_ALL_actual_WORD_multiplicities_equal
    (first second : ElectionUEEBranchClassMultiset) : first=second ↔
      ∀ word,electionUEEBranchMultisetMultiplicity first word=electionUEEBranchMultisetMultiplicity second word := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      exact ⟨fun same word=>congrArg (fun bag=>electionUEEBranchMultisetMultiplicity bag word) same,
        fun counts=>Quotient.sound ((election_UEE_ENTIRE_BRANCH_family_isomorphism_IFF_ALL_actual_WORD_multiplicities_equal first second).mpr counts)⟩

abbrev ElectionUEEBoundedBranchClassWords (n : Nat) :=
  {word : ElectionUEEBranchClassWord//electionUEEBranchClassWordWeight word≤n}

noncomputable def electionUEEBoundedBranchGradeLabels (n : Nat) :
    LabelIso (ElectionUEEBoundedBranchClassWords n)
      (Σ k : Fin (n+1),ElectionUEENonemptyChildWords k.val) where
  forward word:=⟨⟨electionUEEBranchClassWordWeight word.val,by omega⟩,
    ⟨word.val.val,word.val.property,rfl⟩⟩
  backward word:=⟨⟨word.snd.val,word.snd.property.1⟩,by
    change (word.snd.val.map electionUEERootedChildClassWeight).sum≤n
    rw [word.snd.property.2]
    omega⟩
  left_inverse _:=Subtype.ext (Subtype.ext rfl)
  right_inverse := by
    rintro ⟨⟨k,bounded⟩,word,nonempty,weight⟩
    dsimp
    cases weight
    rfl

noncomputable def electionUEEBoundedBranchWordsListing (n : Nat) :
    FiniteListing (ElectionUEEBoundedBranchClassWords n) :=
  let source:=sigmaListing (finListing (n+1)) (fun k=>electionUEENonemptyChildWordsListing k.val)
  let labels:=(electionUEEBoundedBranchGradeLabels n).symm
  listingFromCover (source.elements.map labels.forward) (fun word=>
    List.mem_map.mpr ⟨labels.backward word,source.complete _,labels.right_inverse word⟩)

noncomputable def electionUEEBoundedBranchWordPositions (n : Nat) :=
  listingLabelIso (electionUEEBoundedBranchWordsListing n)

noncomputable def electionUEEBranchMultiplicityFamily (n : Nat)
    (counts : ElectionUEEBoundedBranchClassWords n→Nat) : ElectionUEEFiniteBranchWordFamily where
  slots:=Σ i : Fin (electionUEEBoundedBranchWordsListing n).elements.length,
    Fin (counts ((electionUEEBoundedBranchWordPositions n).backward i))
  indices:=sigmaListing (finListing _) (fun i=>finListing (counts ((electionUEEBoundedBranchWordPositions n).backward i)))
  words slot:=((electionUEEBoundedBranchWordPositions n).backward slot.fst).val

noncomputable def electionUEEBranchMultiplicityFibreLabels (n : Nat)
    (counts : ElectionUEEBoundedBranchClassWords n→Nat) (word : ElectionUEEBoundedBranchClassWords n) :
    LabelIso (TagFiber (electionUEEBranchMultiplicityFamily n counts).words word.val) (Fin (counts word)) where
  forward slot:=⟨slot.val.snd.val,by
    have same:(electionUEEBoundedBranchWordPositions n).backward slot.val.fst=word:=Subtype.ext slot.property
    have bound:=slot.val.snd.isLt
    change slot.val.snd.val<counts ((electionUEEBoundedBranchWordPositions n).backward slot.val.fst) at bound
    exact Nat.lt_of_lt_of_le bound (Nat.le_of_eq (congrArg counts same))⟩
  backward j:=⟨⟨(electionUEEBoundedBranchWordPositions n).forward word,
    ⟨j.val,by rw [(electionUEEBoundedBranchWordPositions n).left_inverse];exact j.isLt⟩⟩,
    congrArg Subtype.val ((electionUEEBoundedBranchWordPositions n).left_inverse word)⟩
  left_inverse := by
    intro slot
    apply Subtype.ext
    have same:(electionUEEBoundedBranchWordPositions n).backward slot.val.fst=word:=Subtype.ext slot.property
    have index:(electionUEEBoundedBranchWordPositions n).forward word=slot.val.fst:=
      (congrArg (electionUEEBoundedBranchWordPositions n).forward same).symm.trans
        ((electionUEEBoundedBranchWordPositions n).right_inverse slot.val.fst)
    rcases slot with ⟨⟨i,j⟩,property⟩
    change (Sigma.mk _ _ : (electionUEEBranchMultiplicityFamily n counts).slots)=Sigma.mk i j
    dsimp at index
    cases index
    rfl
  right_inverse _:=Fin.ext rfl

theorem election_UEE_ENTIRE_independent_multiplicity_FAMILY_recovers_EVERY_supplied_WORD_count
    (n : Nat) (counts : ElectionUEEBoundedBranchClassWords n→Nat) (word : ElectionUEEBoundedBranchClassWords n) :
    electionUEEBranchFamilyMultiplicity (electionUEEBranchMultiplicityFamily n counts) word.val=counts word := by
  let labels:=electionUEEBranchMultiplicityFibreLabels n counts word
  exact (bijection_listing_length _ (finListing (counts word)) labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (fin_listing_length _)

theorem election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_EXACT_weighted_VECTOR_mass
    (n : Nat) (counts : ElectionUEEBoundedBranchClassWords n→Nat) :
    electionUEEBranchWordFamilyWeight (electionUEEBranchMultiplicityFamily n counts)=
      ((electionUEEBoundedBranchWordsListing n).elements.map (fun word=>counts word*electionUEEBranchClassWordWeight word.val)).sum := by
  change (((sigmaListing (finListing _) (fun i=>finListing (counts ((electionUEEBoundedBranchWordPositions n).backward i)))).elements.map
    (fun slot=>electionUEEBranchClassWordWeight ((electionUEEBoundedBranchWordPositions n).backward slot.fst).val)).sum)=_
  rw [weighted_sigma_sum]
  have inner:∀ i : Fin (electionUEEBoundedBranchWordsListing n).elements.length,
    (((finListing (counts ((electionUEEBoundedBranchWordPositions n).backward i))).elements.map
      (fun _=>electionUEEBranchClassWordWeight ((electionUEEBoundedBranchWordPositions n).backward i).val)).sum)=
      counts ((electionUEEBoundedBranchWordPositions n).backward i)*electionUEEBranchClassWordWeight ((electionUEEBoundedBranchWordPositions n).backward i).val:=by
    intro i
    rw [sum_map_constant,fin_listing_length]
  rw [congrArg List.sum (List.map_congr_left (fun i _=>inner i))]
  exact weighted_sum_relabel (finListing _) (electionUEEBoundedBranchWordsListing n)
    (electionUEEBoundedBranchWordPositions n).symm _ _ (fun _=>rfl)

theorem election_UEE_ENTIRE_BRANCH_family_EVERY_slot_weight_IS_bounded_BY_ENTIRE_mass
    (family : ElectionUEEFiniteBranchWordFamily) (slot : family.slots) :
    electionUEEBranchClassWordWeight (family.words slot)≤electionUEEBranchWordFamilyWeight family := by
  have member:=family.indices.complete slot
  change electionUEEBranchClassWordWeight (family.words slot)≤
    (family.indices.elements.map (fun i=>electionUEEBranchClassWordWeight (family.words i))).sum
  generalize family.indices.elements=items at member ⊢
  induction items with
  | nil=>cases member
  | cons i rest ih=>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp member with same|member
    · cases same;omega
    · have bound:=ih member;omega

theorem election_UEE_ENTIRE_BRANCH_family_multiplicity_IS_ZERO_outside_ENTIRE_mass
    (family : ElectionUEEFiniteBranchWordFamily) (word : ElectionUEEBranchClassWord)
    (outside : electionUEEBranchWordFamilyWeight family<electionUEEBranchClassWordWeight word) :
    electionUEEBranchFamilyMultiplicity family word=0 := by
  have empty:∀ slot : TagFiber family.words word,False:=by
    intro slot
    have bound:=election_UEE_ENTIRE_BRANCH_family_EVERY_slot_weight_IS_bounded_BY_ENTIRE_mass family slot.val
    rw [slot.property] at bound
    omega
  exact (cardinality_from_listing ⟨tagFiberListing family.indices family.words word⟩ _).symm.trans
    (cardinality_empty _ empty)

theorem election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_ZERO_entries_outside_bounded_ALPHABET
    (n : Nat) (counts : ElectionUEEBoundedBranchClassWords n→Nat) (word : ElectionUEEBranchClassWord)
    (outside : n<electionUEEBranchClassWordWeight word) :
    electionUEEBranchFamilyMultiplicity (electionUEEBranchMultiplicityFamily n counts) word=0 := by
  have empty:∀ slot : TagFiber (electionUEEBranchMultiplicityFamily n counts).words word,False:=by
    intro slot
    have bound:=((electionUEEBoundedBranchWordPositions n).backward slot.val.fst).property
    change electionUEEBranchClassWordWeight ((electionUEEBranchMultiplicityFamily n counts).words slot.val)≤n at bound
    rw [slot.property] at bound
    omega
  exact (cardinality_from_listing ⟨tagFiberListing (electionUEEBranchMultiplicityFamily n counts).indices
    (electionUEEBranchMultiplicityFamily n counts).words word⟩ _).symm.trans (cardinality_empty _ empty)

theorem election_UEE_ENTIRE_EVERY_original_BRANCH_family_reconstructed_BY_ALL_bounded_WORD_multiplicities
    (n : Nat) (family : ElectionUEEFiniteBranchWordFamily) (bounded : electionUEEBranchWordFamilyWeight family≤n) :
    electionUEEBranchWordFamilySetoid.r family
      (electionUEEBranchMultiplicityFamily n (fun word=>electionUEEBranchFamilyMultiplicity family word.val)) := by
  apply (election_UEE_ENTIRE_BRANCH_family_isomorphism_IFF_ALL_actual_WORD_multiplicities_equal _ _).mpr
  intro word
  by_cases within:electionUEEBranchClassWordWeight word≤n
  · exact (election_UEE_ENTIRE_independent_multiplicity_FAMILY_recovers_EVERY_supplied_WORD_count n (fun word=>electionUEEBranchFamilyMultiplicity family word.val) ⟨word,within⟩).symm
  · have outside:n<electionUEEBranchClassWordWeight word:=by omega
    exact (election_UEE_ENTIRE_BRANCH_family_multiplicity_IS_ZERO_outside_ENTIRE_mass family word (by omega)).trans
      (election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_ZERO_entries_outside_bounded_ALPHABET n _ word outside).symm

/-- All natural-valued multiplicity vectors on the FULL actual bounded
branch alphabet, with EXACT total mass. No realizability premise. -/
abbrev ElectionUEEBranchMultiplicityVectors (n : Nat) :=
  {counts : ElectionUEEBoundedBranchClassWords n→Nat//
    ((electionUEEBoundedBranchWordsListing n).elements.map
      (fun word=>counts word*electionUEEBranchClassWordWeight word.val)).sum=n}

theorem election_UEE_ENTIRE_ALL_bounded_WORD_multiplicities_HAVE_EXACT_original_MULTISET_mass
    (n : Nat) (multiset : ElectionUEEBranchClassMultiset) (mass : electionUEEBranchClassMultisetWeight multiset=n) :
    ((electionUEEBoundedBranchWordsListing n).elements.map
      (fun word=>electionUEEBranchMultisetMultiplicity multiset word.val*electionUEEBranchClassWordWeight word.val)).sum=n := by
  induction multiset using Quotient.inductionOn with
  | h family=>
    change electionUEEBranchWordFamilyWeight family=n at mass
    have recovers:=election_UEE_ENTIRE_EVERY_original_BRANCH_family_reconstructed_BY_ALL_bounded_WORD_multiplicities n family (Nat.le_of_eq mass)
    have weights:=election_UEE_ENTIRE_independent_BRANCH_family_weight_preserved_BY_multiset_ISOMORPHISM _ _ recovers
    exact (election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_EXACT_weighted_VECTOR_mass n _).symm.trans
      (weights.symm.trans mass)

noncomputable def electionUEEBranchMultisetToMultiplicityVector (n : Nat)
    (multiset : {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}) :
    ElectionUEEBranchMultiplicityVectors n :=
  ⟨fun word=>electionUEEBranchMultisetMultiplicity multiset.val word.val,
    election_UEE_ENTIRE_ALL_bounded_WORD_multiplicities_HAVE_EXACT_original_MULTISET_mass n multiset.val multiset.property⟩

noncomputable def electionUEEMultiplicityVectorToBranchMultiset (n : Nat)
    (counts : ElectionUEEBranchMultiplicityVectors n) :
    {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n} :=
  ⟨Quotient.mk electionUEEBranchWordFamilySetoid (electionUEEBranchMultiplicityFamily n counts.val),
    (election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_EXACT_weighted_VECTOR_mass n counts.val).trans counts.property⟩

theorem election_UEE_ENTIRE_actual_BRANCH_MULTISET_recovered_BY_independent_multiplicity_VECTOR
    (n : Nat) (multiset : {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}) :
    electionUEEMultiplicityVectorToBranchMultiset n (electionUEEBranchMultisetToMultiplicityVector n multiset)=multiset := by
  apply Subtype.ext
  rcases multiset with ⟨multiset,mass⟩
  induction multiset using Quotient.inductionOn with
  | h family=>
    exact (Quotient.sound (election_UEE_ENTIRE_EVERY_original_BRANCH_family_reconstructed_BY_ALL_bounded_WORD_multiplicities n family
      (Nat.le_of_eq mass))).symm

theorem election_UEE_ENTIRE_EVERY_independent_multiplicity_VECTOR_recovered_BY_actual_BRANCH_MULTISET
    (n : Nat) (counts : ElectionUEEBranchMultiplicityVectors n) :
    electionUEEBranchMultisetToMultiplicityVector n (electionUEEMultiplicityVectorToBranchMultiset n counts)=counts := by
  apply Subtype.ext
  funext word
  exact election_UEE_ENTIRE_independent_multiplicity_FAMILY_recovers_EVERY_supplied_WORD_count n counts.val word

noncomputable def electionUEEBranchMultisetMultiplicityLabels (n : Nat) :
    LabelIso {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}
      (ElectionUEEBranchMultiplicityVectors n) where
  forward:=electionUEEBranchMultisetToMultiplicityVector n
  backward:=electionUEEMultiplicityVectorToBranchMultiset n
  left_inverse:=election_UEE_ENTIRE_actual_BRANCH_MULTISET_recovered_BY_independent_multiplicity_VECTOR n
  right_inverse:=election_UEE_ENTIRE_EVERY_independent_multiplicity_VECTOR_recovered_BY_actual_BRANCH_MULTISET n

noncomputable def electionUEEBranchMultisetPopulationLabels (n : Nat) :
    LabelIso {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=(finListing n).elements.length}
      {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n} where
  forward bag:=⟨bag.val,bag.property.trans (fin_listing_length n)⟩
  backward bag:=⟨bag.val,bag.property.trans (fin_listing_length n).symm⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

noncomputable def electionUEEOriginalRootedMultiplicityLabels (n : Nat) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n))) (ElectionUEEBranchMultiplicityVectors n) :=
  (electionUEEOriginalRootedMultisetLabels (finListing n)).trans ((electionUEEBranchMultisetPopulationLabels n).trans (electionUEEBranchMultisetMultiplicityLabels n))

noncomputable def electionUEEBranchMultiplicityVectorListing (n : Nat) : FiniteListing (ElectionUEEBranchMultiplicityVectors n) :=
  let source:=quotientListing (electionUEEOriginalRootedGraphListing (finListing n)) (electionUEEOriginalRootedIsomorphismSetoid (Fin n))
  let labels:=electionUEEOriginalRootedMultiplicityLabels n
  listingFromCover (source.elements.map labels.forward) (fun counts=>
    List.mem_map.mpr ⟨labels.backward counts,source.complete _,labels.right_inverse counts⟩)

/-- Genuine ALL-order original A(n), including ZERO, counts ALL finite
multiplicity vectors on the actual full branch-word alphabet. -/
theorem election_UEE_ENTIRE_original_ROOTED_A_coefficient_COUNTS_ALL_independent_WEIGHTED_MULTIPLICITY_VECTORS
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      finiteCardinality ⟨electionUEEBranchMultiplicityVectorListing n⟩ := by
  let labels:=electionUEEOriginalRootedMultiplicityLabels n
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_EVERY_multiplicity_VECTOR_entry_IS_bounded_BY_original_PRIVATE_population
    (n : Nat) (counts : ElectionUEEBranchMultiplicityVectors n) (word : ElectionUEEBoundedBranchClassWords n) :
    counts.val word≤n := by
  have member:word∈(electionUEEBoundedBranchWordsListing n).elements:=(electionUEEBoundedBranchWordsListing n).complete word
  have entryBound:∀ items : List (ElectionUEEBoundedBranchClassWords n),word∈items→
      counts.val word*electionUEEBranchClassWordWeight word.val≤
        (items.map (fun w=>counts.val w*electionUEEBranchClassWordWeight w.val)).sum:=by
    intro items
    induction items with
    | nil=>intro member;cases member
    | cons w rest ih=>
      intro member
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp member with same|member
      · cases same;omega
      · have smaller:=ih member;omega
  have term:=entryBound (electionUEEBoundedBranchWordsListing n).elements member
  have positive:=election_UEE_ENTIRE_EVERY_branch_CLASS_WORD_has_POSITIVE_weight word.val
  have product:=Nat.mul_le_mul_left (counts.val word) (show 1≤electionUEEBranchClassWordWeight word.val by omega)
  simp only [Nat.mul_one] at product
  rw [counts.property] at term
  omega

abbrev ElectionUEEFiniteBranchMultiplicityVectors (n : Nat) :=
  {counts : ElectionUEEBoundedBranchClassWords n→Fin (n+1)//
    ((electionUEEBoundedBranchWordsListing n).elements.map
      (fun word=>(counts word).val*electionUEEBranchClassWordWeight word.val)).sum=n}

noncomputable def electionUEEFiniteBranchMultiplicityLabels (n : Nat) :
    LabelIso (ElectionUEEBranchMultiplicityVectors n) (ElectionUEEFiniteBranchMultiplicityVectors n) where
  forward counts:=⟨fun word=>⟨counts.val word,Nat.lt_succ_of_le
    (election_UEE_ENTIRE_EVERY_multiplicity_VECTOR_entry_IS_bounded_BY_original_PRIVATE_population n counts word)⟩,counts.property⟩
  backward counts:=⟨fun word=>(counts.val word).val,counts.property⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse counts:=by
    apply Subtype.ext
    funext word
    exact Fin.ext rfl

noncomputable def electionUEEAllFiniteBranchMultiplicityAssignments (n : Nat) :
    FiniteListing (ElectionUEEBoundedBranchClassWords n→Fin (n+1)) :=
  generalPiListing (electionUEEBoundedBranchWordsListing n) (fun _=>finListing (n+1))

noncomputable def electionUEEFiniteBranchMultiplicityVectorListing (n : Nat) :
    FiniteListing (ElectionUEEFiniteBranchMultiplicityVectors n) :=
  subtypeListing (electionUEEAllFiniteBranchMultiplicityAssignments n) _

noncomputable def electionUEEOriginalRootedFiniteMultiplicityLabels (n : Nat) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n))) (ElectionUEEFiniteBranchMultiplicityVectors n) :=
  (electionUEEOriginalRootedMultiplicityLabels n).trans (electionUEEFiniteBranchMultiplicityLabels n)

/-- A finite scalar enumeration of ALL original rooted graph classes,
using ONLY actual bounded branch-word classes and exact integer counts. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_IS_EXACT_finite_WEIGHTED_multiplicity_VECTOR_count
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      finiteCardinality ⟨electionUEEFiniteBranchMultiplicityVectorListing n⟩ := by
  let labels:=electionUEEOriginalRootedFiniteMultiplicityLabels n
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_IS_explicit_integer_SUM_over_ALL_bounded_multiplicities
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      ((electionUEEAllFiniteBranchMultiplicityAssignments n).elements.map (fun counts=>
        if ((electionUEEBoundedBranchWordsListing n).elements.map
          (fun word=>(counts word).val*electionUEEBranchClassWordWeight word.val)).sum=n then 1 else 0)).sum := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_IS_EXACT_finite_WEIGHTED_multiplicity_VECTOR_count,
    cardinality_from_listing _ (electionUEEFiniteBranchMultiplicityVectorListing n)]
  have counted:=weighted_subtype_sum (electionUEEAllFiniteBranchMultiplicityAssignments n)
    (fun counts=>((electionUEEBoundedBranchWordsListing n).elements.map
      (fun word=>(counts word).val*electionUEEBranchClassWordWeight word.val)).sum=n) (fun _=>1)
  rw [sum_map_constant,Nat.mul_one] at counted
  exact counted

noncomputable def electionUEEBoundedBranchWordGradeLabels (n k : Nat) (bounded : k≤n) :
    LabelIso {word : ElectionUEEBoundedBranchClassWords n//electionUEEBranchClassWordWeight word.val=k}
      (ElectionUEENonemptyChildWords k) where
  forward word:=⟨word.val.val.val,word.val.val.property,word.property⟩
  backward word:=⟨⟨⟨word.val,word.property.1⟩,by
    change (word.val.map electionUEERootedChildClassWeight).sum≤n
    rw [word.property.2]
    exact bounded⟩,word.property.2⟩
  left_inverse _:=Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse _:=Subtype.ext rfl

/-- Each grade of the FULL actual multiplicity alphabet is counted by
the genuine original branch coefficient S(k), including empty grade ZERO. -/
theorem election_UEE_ENTIRE_EVERY_actual_multiplicity_ALPHABET_grade_count_IS_original_BRANCH_S
    (n k : Nat) (bounded : k≤n) :
    finiteCardinality ⟨subtypeListing (electionUEEBoundedBranchWordsListing n)
      (fun word=>electionUEEBranchClassWordWeight word.val=k)⟩=electionUEEOriginalBranchUnlabeledNumber k := by
  let labels:=electionUEEBoundedBranchWordGradeLabels n k bounded
  exact (cardinality_bijection _ ⟨electionUEENonemptyChildWordsListing k⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count k).symm

theorem election_UEE_ENTIRE_FULL_bounded_multiplicity_ALPHABET_count_IS_SUM_of_original_BRANCH_S_coefficients
    (n : Nat) : finiteCardinality ⟨electionUEEBoundedBranchWordsListing n⟩=
      ((finListing (n+1)).elements.map (fun k=>electionUEEOriginalBranchUnlabeledNumber k.val)).sum := by
  let source:=sigmaListing (finListing (n+1)) (fun k=>electionUEENonemptyChildWordsListing k.val)
  let labels:=electionUEEBoundedBranchGradeLabels n
  have transported:=cardinality_bijection ⟨electionUEEBoundedBranchWordsListing n⟩ ⟨source⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted:=cardinality_sigma (finListing (n+1)) (fun k=>⟨electionUEENonemptyChildWordsListing k.val⟩) ⟨source⟩
  refine transported.trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  exact (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count k.val).symm

noncomputable def electionUEEOriginalBranchGradeNumericLabels (k : Nat) :
    LabelIso (ElectionUEENonemptyChildWords k) (Fin (electionUEEOriginalBranchUnlabeledNumber k)) :=
  equalSizeLabelIso (electionUEENonemptyChildWordsListing k) (finListing (electionUEEOriginalBranchUnlabeledNumber k)) (by
    have size: (electionUEENonemptyChildWordsListing k).elements.length=electionUEEOriginalBranchUnlabeledNumber k:=
      (cardinality_from_listing ⟨electionUEENonemptyChildWordsListing k⟩ _).symm.trans
        (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count k).symm
    exact size.trans (fin_listing_length _).symm)

abbrev ElectionUEEOriginalBranchScalarAlphabet (n : Nat) :=
  Σ k : Fin (n+1),Fin (electionUEEOriginalBranchUnlabeledNumber k.val)

noncomputable def electionUEEOriginalBranchScalarAlphabetListing (n : Nat) :
    FiniteListing (ElectionUEEOriginalBranchScalarAlphabet n) :=
  sigmaListing (finListing (n+1)) (fun k=>finListing (electionUEEOriginalBranchUnlabeledNumber k.val))

noncomputable def electionUEEOriginalBranchAlphabetNumericLabels (n : Nat) :
    LabelIso (ElectionUEEBoundedBranchClassWords n) (ElectionUEEOriginalBranchScalarAlphabet n) :=
  (electionUEEBoundedBranchGradeLabels n).trans
    (fiberwiseLabelIso (fun k : Fin (n+1)=>electionUEEOriginalBranchGradeNumericLabels k.val))

theorem election_UEE_ENTIRE_actual_BRANCH_ALPHABET_numeric_LABELS_preserve_EVERY_original_weight
    (n : Nat) (word : ElectionUEEBoundedBranchClassWords n) :
    ((electionUEEOriginalBranchAlphabetNumericLabels n).forward word).fst.val=electionUEEBranchClassWordWeight word.val := rfl

theorem election_UEE_ENTIRE_numeric_BRANCH_ALPHABET_inverse_LABELS_preserve_EVERY_original_weight
    (n : Nat) (index : ElectionUEEOriginalBranchScalarAlphabet n) :
    electionUEEBranchClassWordWeight ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index).val=index.fst.val :=
  (election_UEE_ENTIRE_actual_BRANCH_ALPHABET_numeric_LABELS_preserve_EVERY_original_weight n
    ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index)).symm.trans
    (congrArg (fun i : ElectionUEEOriginalBranchScalarAlphabet n=>i.fst.val)
      ((electionUEEOriginalBranchAlphabetNumericLabels n).right_inverse index))

/-- This stock is entirely scalar: S(k) independent classes in each
grade k, with integer multiplicities in [0,n] and exact total mass n. -/
abbrev ElectionUEEOriginalScalarMultiplicityVectors (n : Nat) :=
  {counts : ElectionUEEOriginalBranchScalarAlphabet n→Fin (n+1)//
    ((electionUEEOriginalBranchScalarAlphabetListing n).elements.map
      (fun index=>(counts index).val*index.fst.val)).sum=n}

noncomputable def electionUEEActualToScalarMultiplicityCode (n : Nat)
    (counts : ElectionUEEFiniteBranchMultiplicityVectors n) : ElectionUEEOriginalScalarMultiplicityVectors n :=
  ⟨fun index=>counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index),by
    have transport:=weighted_sum_relabel (electionUEEOriginalBranchScalarAlphabetListing n)
      (electionUEEBoundedBranchWordsListing n) (electionUEEOriginalBranchAlphabetNumericLabels n).symm
      (fun index=>(counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index)).val*index.fst.val)
      (fun word=>(counts.val word).val*electionUEEBranchClassWordWeight word.val) (by
        intro index
        change (counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index)).val*index.fst.val=
          (counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index)).val*
            electionUEEBranchClassWordWeight ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index).val
        exact congrArg (fun k=>(counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index)).val*k)
          (election_UEE_ENTIRE_numeric_BRANCH_ALPHABET_inverse_LABELS_preserve_EVERY_original_weight n index).symm)
    exact transport.trans counts.property⟩

noncomputable def electionUEEScalarToActualMultiplicityCode (n : Nat)
    (counts : ElectionUEEOriginalScalarMultiplicityVectors n) : ElectionUEEFiniteBranchMultiplicityVectors n :=
  ⟨fun word=>counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).forward word),by
    exact (weighted_sum_relabel (electionUEEBoundedBranchWordsListing n)
      (electionUEEOriginalBranchScalarAlphabetListing n) (electionUEEOriginalBranchAlphabetNumericLabels n)
      (fun word=>(counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).forward word)).val*electionUEEBranchClassWordWeight word.val)
      (fun index=>(counts.val index).val*index.fst.val) (fun word=>
        congrArg (fun k=>(counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).forward word)).val*k)
          (election_UEE_ENTIRE_actual_BRANCH_ALPHABET_numeric_LABELS_preserve_EVERY_original_weight n word).symm)).trans counts.property⟩

theorem election_UEE_ENTIRE_actual_multiplicity_VECTOR_recovered_BY_original_S_SCALAR_code
    (n : Nat) (counts : ElectionUEEFiniteBranchMultiplicityVectors n) :
    electionUEEScalarToActualMultiplicityCode n (electionUEEActualToScalarMultiplicityCode n counts)=counts := by
  apply Subtype.ext
  funext word
  change counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).backward
    ((electionUEEOriginalBranchAlphabetNumericLabels n).forward word))=counts.val word
  exact congrArg counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).left_inverse word)

theorem election_UEE_ENTIRE_EVERY_original_S_SCALAR_multiplicity_VECTOR_recovered_BY_actual_code
    (n : Nat) (counts : ElectionUEEOriginalScalarMultiplicityVectors n) :
    electionUEEActualToScalarMultiplicityCode n (electionUEEScalarToActualMultiplicityCode n counts)=counts := by
  apply Subtype.ext
  funext index
  change counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).forward
    ((electionUEEOriginalBranchAlphabetNumericLabels n).backward index))=counts.val index
  exact congrArg counts.val ((electionUEEOriginalBranchAlphabetNumericLabels n).right_inverse index)

noncomputable def electionUEEActualToScalarMultiplicityLabels (n : Nat) :
    LabelIso (ElectionUEEFiniteBranchMultiplicityVectors n) (ElectionUEEOriginalScalarMultiplicityVectors n) where
  forward:=electionUEEActualToScalarMultiplicityCode n
  backward:=electionUEEScalarToActualMultiplicityCode n
  left_inverse:=election_UEE_ENTIRE_actual_multiplicity_VECTOR_recovered_BY_original_S_SCALAR_code n
  right_inverse:=election_UEE_ENTIRE_EVERY_original_S_SCALAR_multiplicity_VECTOR_recovered_BY_actual_code n

noncomputable def electionUEEAllOriginalScalarMultiplicityAssignments (n : Nat) :
    FiniteListing (ElectionUEEOriginalBranchScalarAlphabet n→Fin (n+1)) :=
  generalPiListing (electionUEEOriginalBranchScalarAlphabetListing n) (fun _=>finListing (n+1))

noncomputable def electionUEEOriginalScalarMultiplicityVectorListing (n : Nat) :
    FiniteListing (ElectionUEEOriginalScalarMultiplicityVectors n) :=
  subtypeListing (electionUEEAllOriginalScalarMultiplicityAssignments n) _

noncomputable def electionUEEOriginalRootedScalarMultiplicityLabels (n : Nat) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin n))) (ElectionUEEOriginalScalarMultiplicityVectors n) :=
  (electionUEEOriginalRootedFiniteMultiplicityLabels n).trans (electionUEEActualToScalarMultiplicityLabels n)

/-- BOTH whole original graph-class/scalar-matrix maps and inverses
give the exact ALL-order arithmetic multiplicity count, without a
grammar, realizability, recurrence or coefficient oracle. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_COUNTS_ALL_independent_original_S_graded_SCALAR_multiplicity_MATRICES
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      finiteCardinality ⟨electionUEEOriginalScalarMultiplicityVectorListing n⟩ := by
  let labels:=electionUEEOriginalRootedScalarMultiplicityLabels n
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_original_S_graded_SCALAR_multiplicity_total_IS_EXACT_double_integer_SUM
    (n : Nat) (counts : ElectionUEEOriginalBranchScalarAlphabet n→Fin (n+1)) :
    ((electionUEEOriginalBranchScalarAlphabetListing n).elements.map
      (fun index=>(counts index).val*index.fst.val)).sum=
      ((finListing (n+1)).elements.map (fun k=>
        ((finListing (electionUEEOriginalBranchUnlabeledNumber k.val)).elements.map
          (fun i=>(counts ⟨k,i⟩).val*k.val)).sum)).sum :=
  weighted_sigma_sum (finListing (n+1)) (fun k=>finListing (electionUEEOriginalBranchUnlabeledNumber k.val)) _

/-- Exact finite formula using ONLY the original scalar S coefficients:
A(n) counts every matrix 0<=m(k,i)<=n whose sum k*m(k,i) equals n.
This is the genuine multiplicity count underlying the Euler product;
the exp/Adams and scalar-evaluator joins remain separate obligations. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_IS_EXACT_integer_multiplicity_FORMULA_over_original_BRANCH_S
    (n : Nat) : electionUEEOriginalRootedUnlabeledNumber n=
      ((electionUEEAllOriginalScalarMultiplicityAssignments n).elements.map (fun counts=>
        if ((finListing (n+1)).elements.map (fun k=>
          ((finListing (electionUEEOriginalBranchUnlabeledNumber k.val)).elements.map
            (fun i=>(counts ⟨k,i⟩).val*k.val)).sum)).sum=n then 1 else 0)).sum := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_COUNTS_ALL_independent_original_S_graded_SCALAR_multiplicity_MATRICES,
    cardinality_from_listing _ (electionUEEOriginalScalarMultiplicityVectorListing n)]
  have counted:=weighted_subtype_sum (electionUEEAllOriginalScalarMultiplicityAssignments n)
    (fun counts=>((electionUEEOriginalBranchScalarAlphabetListing n).elements.map
      (fun index=>(counts index).val*index.fst.val)).sum=n) (fun _=>1)
  rw [sum_map_constant,Nat.mul_one] at counted
  refine counted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [election_UEE_ENTIRE_original_S_graded_SCALAR_multiplicity_total_IS_EXACT_double_integer_SUM]

end


section
open Classical

noncomputable def electionUEEBranchCappedMultiplicityMass (cap : Nat)
    (counts : ElectionUEEBoundedBranchClassWords cap→Nat) : Nat :=
  ((electionUEEBoundedBranchWordsListing cap).elements.map
    (fun word=>counts word*electionUEEBranchClassWordWeight word.val)).sum

abbrev ElectionUEEBranchCappedMultiplicityVectors (cap mass : Nat) :=
  {counts : ElectionUEEBoundedBranchClassWords cap→Nat//electionUEEBranchCappedMultiplicityMass cap counts=mass}

theorem election_UEE_ENTIRE_genuine_MULTISET_mass_recovers_ALL_larger_cap_multiplicity_TOTALS
    (cap mass : Nat) (bounded : mass≤cap) (bag : ElectionUEEBranchClassMultiset)
    (weight : electionUEEBranchClassMultisetWeight bag=mass) :
    electionUEEBranchCappedMultiplicityMass cap (fun word=>electionUEEBranchMultisetMultiplicity bag word.val)=mass := by
  induction bag using Quotient.inductionOn with
  | h family=>
    change electionUEEBranchWordFamilyWeight family=mass at weight
    have related:=election_UEE_ENTIRE_EVERY_original_BRANCH_family_reconstructed_BY_ALL_bounded_WORD_multiplicities cap family (by omega)
    have same:=election_UEE_ENTIRE_independent_BRANCH_family_weight_preserved_BY_multiset_ISOMORPHISM _ _ related
    exact (election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_EXACT_weighted_VECTOR_mass cap _).symm.trans
      (same.symm.trans weight)

noncomputable def electionUEEMultisetCappedMultiplicityCode (cap mass : Nat) (bounded : mass≤cap)
    (bag : {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=mass}) :
    ElectionUEEBranchCappedMultiplicityVectors cap mass :=
  ⟨fun word=>electionUEEBranchMultisetMultiplicity bag.val word.val,
    election_UEE_ENTIRE_genuine_MULTISET_mass_recovers_ALL_larger_cap_multiplicity_TOTALS cap mass bounded bag.val bag.property⟩

noncomputable def electionUEECappedMultiplicityMultisetCode (cap mass : Nat)
    (counts : ElectionUEEBranchCappedMultiplicityVectors cap mass) :
    {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=mass} :=
  ⟨Quotient.mk electionUEEBranchWordFamilySetoid (electionUEEBranchMultiplicityFamily cap counts.val),
    (election_UEE_ENTIRE_independent_multiplicity_FAMILY_has_EXACT_weighted_VECTOR_mass cap counts.val).trans counts.property⟩

theorem election_UEE_ENTIRE_genuine_MULTISET_recovered_BY_EVERY_larger_cap_VECTOR
    (cap mass : Nat) (bounded : mass≤cap)
    (bag : {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=mass}) :
    electionUEECappedMultiplicityMultisetCode cap mass (electionUEEMultisetCappedMultiplicityCode cap mass bounded bag)=bag := by
  apply Subtype.ext
  rcases bag with ⟨bag,weight⟩
  induction bag using Quotient.inductionOn with
  | h family=>
    exact (Quotient.sound (election_UEE_ENTIRE_EVERY_original_BRANCH_family_reconstructed_BY_ALL_bounded_WORD_multiplicities cap family
      (show electionUEEBranchWordFamilyWeight family≤cap by change electionUEEBranchWordFamilyWeight family=mass at weight;omega))).symm

theorem election_UEE_ENTIRE_EVERY_larger_cap_VECTOR_recovered_BY_genuine_MULTISET
    (cap mass : Nat) (bounded : mass≤cap) (counts : ElectionUEEBranchCappedMultiplicityVectors cap mass) :
    electionUEEMultisetCappedMultiplicityCode cap mass bounded (electionUEECappedMultiplicityMultisetCode cap mass counts)=counts := by
  apply Subtype.ext
  funext word
  exact election_UEE_ENTIRE_independent_multiplicity_FAMILY_recovers_EVERY_supplied_WORD_count cap counts.val word

noncomputable def electionUEEMultisetCappedMultiplicityLabels (cap mass : Nat) (bounded : mass≤cap) :
    LabelIso {bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=mass}
      (ElectionUEEBranchCappedMultiplicityVectors cap mass) where
  forward:=electionUEEMultisetCappedMultiplicityCode cap mass bounded
  backward:=electionUEECappedMultiplicityMultisetCode cap mass
  left_inverse:=election_UEE_ENTIRE_genuine_MULTISET_recovered_BY_EVERY_larger_cap_VECTOR cap mass bounded
  right_inverse:=election_UEE_ENTIRE_EVERY_larger_cap_VECTOR_recovered_BY_genuine_MULTISET cap mass bounded

noncomputable def electionUEEOriginalRootedCappedMultiplicityLabels (cap mass : Nat) (bounded : mass≤cap) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid (Fin mass)))
      (ElectionUEEBranchCappedMultiplicityVectors cap mass) :=
  (electionUEEOriginalRootedMultisetLabels (finListing mass)).trans
    ((electionUEEBranchMultisetPopulationLabels mass).trans (electionUEEMultisetCappedMultiplicityLabels cap mass bounded))

noncomputable def electionUEECappedMultiplicityVectorListing (cap mass : Nat) (bounded : mass≤cap) :
    FiniteListing (ElectionUEEBranchCappedMultiplicityVectors cap mass) :=
  let source:=quotientListing (electionUEEOriginalRootedGraphListing (finListing mass)) (electionUEEOriginalRootedIsomorphismSetoid (Fin mass))
  let labels:=electionUEEOriginalRootedCappedMultiplicityLabels cap mass bounded
  listingFromCover (source.elements.map labels.forward) (fun counts=>
    List.mem_map.mpr ⟨labels.backward counts,source.complete _,labels.right_inverse counts⟩)

/-- Enlarging the full alphabet changes NO coefficient: both maps
cover ALL original graphs and ALL exact-mass vectors, at EVERY cap. -/
theorem election_UEE_ENTIRE_original_ROOTED_A_counts_ALL_exact_mass_VECTORS_at_EVERY_larger_cap
    (cap mass : Nat) (bounded : mass≤cap) : electionUEEOriginalRootedUnlabeledNumber mass=
      finiteCardinality ⟨electionUEECappedMultiplicityVectorListing cap mass bounded⟩ := by
  let labels:=electionUEEOriginalRootedCappedMultiplicityLabels cap mass bounded
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def electionUEEBranchMultiplicityAdd (cap : Nat)
    (counts : ElectionUEEBoundedBranchClassWords cap→Nat) (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) :
    ElectionUEEBoundedBranchClassWords cap→Nat :=
  fun entry=>counts entry+(if entry=word then copies else 0)

noncomputable def electionUEEBranchMultiplicityRemove (cap : Nat)
    (counts : ElectionUEEBoundedBranchClassWords cap→Nat) (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) :
    ElectionUEEBoundedBranchClassWords cap→Nat :=
  fun entry=>counts entry-(if entry=word then copies else 0)

theorem election_UEE_ENTIRE_actual_WORD_multiplicity_ADD_has_EXACT_copies_TIMES_weight_mass
    (cap : Nat) (counts : ElectionUEEBoundedBranchClassWords cap→Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) :
    electionUEEBranchCappedMultiplicityMass cap (electionUEEBranchMultiplicityAdd cap counts word copies)=
      electionUEEBranchCappedMultiplicityMass cap counts+copies*electionUEEBranchClassWordWeight word.val := by
  have pointwise:∀ entry,(counts entry+(if entry=word then copies else 0))*electionUEEBranchClassWordWeight entry.val=
    counts entry*electionUEEBranchClassWordWeight entry.val+(if entry=word then copies*electionUEEBranchClassWordWeight word.val else 0):=by
    intro entry
    by_cases same:entry=word <;> simp [same,Nat.add_mul]
  change (((electionUEEBoundedBranchWordsListing cap).elements.map
    (fun entry=>(counts entry+(if entry=word then copies else 0))*electionUEEBranchClassWordWeight entry.val)).sum)=_
  rw [congrArg List.sum (List.map_congr_left (fun entry _=>pointwise entry)),sum_map_add_weights,
    sum_map_single_weight (electionUEEBoundedBranchWordsListing cap).nodup word ((electionUEEBoundedBranchWordsListing cap).complete word)]
  rfl

theorem election_UEE_ENTIRE_actual_WORD_multiplicity_ADD_REMOVE_recovers_EVERY_entry
    (cap : Nat) (counts : ElectionUEEBoundedBranchClassWords cap→Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) :
    electionUEEBranchMultiplicityRemove cap (electionUEEBranchMultiplicityAdd cap counts word copies) word copies=counts := by
  funext entry
  simp only [electionUEEBranchMultiplicityRemove,electionUEEBranchMultiplicityAdd,Nat.add_sub_cancel]

theorem election_UEE_ENTIRE_actual_WORD_multiplicity_REMOVE_ADD_recovers_EVERY_entry
    (cap : Nat) (counts : ElectionUEEBoundedBranchClassWords cap→Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) (available : copies≤counts word) :
    electionUEEBranchMultiplicityAdd cap (electionUEEBranchMultiplicityRemove cap counts word copies) word copies=counts := by
  funext entry
  by_cases same:entry=word
  · subst entry
    simpa [electionUEEBranchMultiplicityAdd,electionUEEBranchMultiplicityRemove] using Nat.sub_add_cancel available
  · simp [electionUEEBranchMultiplicityAdd,electionUEEBranchMultiplicityRemove,same]

theorem election_UEE_ENTIRE_actual_WORD_multiplicity_REMOVE_has_EXACT_remaining_mass
    (cap mass : Nat) (counts : ElectionUEEBranchCappedMultiplicityVectors cap mass)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat) (available : copies≤counts.val word) :
    electionUEEBranchCappedMultiplicityMass cap (electionUEEBranchMultiplicityRemove cap counts.val word copies)=
      mass-copies*electionUEEBranchClassWordWeight word.val := by
  have added:=election_UEE_ENTIRE_actual_WORD_multiplicity_ADD_has_EXACT_copies_TIMES_weight_mass cap
    (electionUEEBranchMultiplicityRemove cap counts.val word copies) word copies
  rw [election_UEE_ENTIRE_actual_WORD_multiplicity_REMOVE_ADD_recovers_EVERY_entry cap counts.val word copies available,counts.property] at added
  omega

noncomputable def electionUEEBranchMultiplicityDeletionForward (cap mass : Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat)
    (counts : {counts : ElectionUEEBranchCappedMultiplicityVectors cap mass//copies≤counts.val word}) :
    ElectionUEEBranchCappedMultiplicityVectors cap (mass-copies*electionUEEBranchClassWordWeight word.val) :=
  ⟨electionUEEBranchMultiplicityRemove cap counts.val.val word copies,
    election_UEE_ENTIRE_actual_WORD_multiplicity_REMOVE_has_EXACT_remaining_mass cap mass counts.val word copies counts.property⟩

noncomputable def electionUEEBranchMultiplicityDeletionBackward (cap mass : Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat)
    (bounded : copies*electionUEEBranchClassWordWeight word.val≤mass)
    (counts : ElectionUEEBranchCappedMultiplicityVectors cap (mass-copies*electionUEEBranchClassWordWeight word.val)) :
    {counts : ElectionUEEBranchCappedMultiplicityVectors cap mass//copies≤counts.val word} :=
  ⟨⟨electionUEEBranchMultiplicityAdd cap counts.val word copies,by
    rw [election_UEE_ENTIRE_actual_WORD_multiplicity_ADD_has_EXACT_copies_TIMES_weight_mass,counts.property]
    omega⟩,by simp [electionUEEBranchMultiplicityAdd]⟩

/-- Deletion of the specified NUMBER of copies preserves every other
actual word count. Both maps cover the ENTIRE smaller original stock;
this is arithmetic multiplicity marking, not a graph-vertex orbit. -/
noncomputable def electionUEEBranchMultiplicityDeletionLabels (cap mass : Nat)
    (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat)
    (bounded : copies*electionUEEBranchClassWordWeight word.val≤mass) :
    LabelIso {counts : ElectionUEEBranchCappedMultiplicityVectors cap mass//copies≤counts.val word}
      (ElectionUEEBranchCappedMultiplicityVectors cap (mass-copies*electionUEEBranchClassWordWeight word.val)) where
  forward:=electionUEEBranchMultiplicityDeletionForward cap mass word copies
  backward:=electionUEEBranchMultiplicityDeletionBackward cap mass word copies bounded
  left_inverse counts:=by
    apply Subtype.ext
    apply Subtype.ext
    exact election_UEE_ENTIRE_actual_WORD_multiplicity_REMOVE_ADD_recovers_EVERY_entry cap counts.val.val word copies counts.property
  right_inverse counts:=by
    apply Subtype.ext
    exact election_UEE_ENTIRE_actual_WORD_multiplicity_ADD_REMOVE_recovers_EVERY_entry cap counts.val word copies

theorem election_UEE_ENTIRE_EVERY_capped_VECTOR_weighted_entry_IS_bounded_BY_exact_original_mass
    (cap mass : Nat) (counts : ElectionUEEBranchCappedMultiplicityVectors cap mass) (word : ElectionUEEBoundedBranchClassWords cap) :
    counts.val word*electionUEEBranchClassWordWeight word.val≤mass := by
  have entryBound:∀ items : List (ElectionUEEBoundedBranchClassWords cap),word∈items→
      counts.val word*electionUEEBranchClassWordWeight word.val≤
        (items.map (fun w=>counts.val w*electionUEEBranchClassWordWeight w.val)).sum:=by
    intro items
    induction items with
    | nil=>intro member;cases member
    | cons w rest ih=>
      intro member
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp member with same|member
      · cases same;omega
      · have smaller:=ih member;omega
  exact Nat.le_trans (entryBound _ ((electionUEEBoundedBranchWordsListing cap).complete word)) (Nat.le_of_eq counts.property)

theorem election_UEE_ENTIRE_EVERY_capped_VECTOR_entry_IS_bounded_BY_exact_original_mass
    (cap mass : Nat) (counts : ElectionUEEBranchCappedMultiplicityVectors cap mass) (word : ElectionUEEBoundedBranchClassWords cap) :
    counts.val word≤mass := by
  have term:=election_UEE_ENTIRE_EVERY_capped_VECTOR_weighted_entry_IS_bounded_BY_exact_original_mass cap mass counts word
  have positive:=election_UEE_ENTIRE_EVERY_branch_CLASS_WORD_has_POSITIVE_weight word.val
  have product:=Nat.mul_le_mul_left (counts.val word) (show 1≤electionUEEBranchClassWordWeight word.val by omega)
  simp only [Nat.mul_one] at product
  omega

/-- The exact marginal count of ALL original weight-mass objects
having at least the specified number of copies of THIS actual word. -/
theorem election_UEE_ENTIRE_original_A_multiplicity_threshold_count_IS_EXACT_smaller_original_A
    (cap mass : Nat) (capBound : mass≤cap) (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat)
    (bounded : copies*electionUEEBranchClassWordWeight word.val≤mass) :
    finiteCardinality ⟨subtypeListing (electionUEECappedMultiplicityVectorListing cap mass capBound)
      (fun counts=>copies≤counts.val word)⟩=
      electionUEEOriginalRootedUnlabeledNumber (mass-copies*electionUEEBranchClassWordWeight word.val) := by
  let labels:=electionUEEBranchMultiplicityDeletionLabels cap mass word copies bounded
  exact (cardinality_bijection _ ⟨electionUEECappedMultiplicityVectorListing cap _ (by omega)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_UEE_ENTIRE_original_ROOTED_A_counts_ALL_exact_mass_VECTORS_at_EVERY_larger_cap cap _ (by omega)).symm

theorem election_UEE_ENTIRE_original_A_multiplicity_threshold_count_IS_ZERO_above_total_mass
    (cap mass : Nat) (capBound : mass≤cap) (word : ElectionUEEBoundedBranchClassWords cap) (copies : Nat)
    (outside : mass<copies*electionUEEBranchClassWordWeight word.val) :
    finiteCardinality ⟨subtypeListing (electionUEECappedMultiplicityVectorListing cap mass capBound)
      (fun counts=>copies≤counts.val word)⟩=0 := by
  apply cardinality_empty
  intro counts
  have bound:=election_UEE_ENTIRE_EVERY_capped_VECTOR_weighted_entry_IS_bounded_BY_exact_original_mass cap mass counts.val word
  have lower:=Nat.mul_le_mul_right (electionUEEBranchClassWordWeight word.val) counts.property
  omega

/-- An arithmetic count is the number of positive thresholds below
it. These marks are multiplicity indices, never original graph orbits. -/
theorem election_UEE_ENTIRE_bounded_multiplicity_IS_SUM_of_ALL_positive_threshold_indicators
    (bound value : Nat) (bounded : value≤bound) : value=
      ((finListing (bound+1)).elements.map (fun j=>if 0<j.val ∧ j.val≤value then 1 else 0)).sum := by
  let labels:LabelIso (Fin value) {j : Fin (bound+1)//0<j.val ∧ j.val≤value}:={
    forward i:=⟨⟨i.val+1,by have lower:=i.isLt;omega⟩,by
      change 0<i.val+1 ∧ i.val+1≤value
      have lower:=i.isLt
      omega⟩
    backward j:=⟨j.val.val-1,by have property:=j.property;omega⟩
    left_inverse i:=Fin.ext (by simp)
    right_inverse j:=by
      apply Subtype.ext
      apply Fin.ext
      change j.val.val-1+1=j.val.val
      have property:=j.property
      omega}
  have sizes:=bijection_listing_length (finListing value)
    (subtypeListing (finListing (bound+1)) (fun j=>0<j.val ∧ j.val≤value))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at sizes
  have counted:=weighted_subtype_sum (finListing (bound+1)) (fun j=>0<j.val ∧ j.val≤value) (fun _=>1)
  rw [sum_map_constant,Nat.mul_one] at counted
  exact sizes.trans counted

theorem election_UEE_ENTIRE_original_A_WORD_multiplicity_SUM_IS_ALL_copy_threshold_COUNTS
    (cap mass : Nat) (capBound : mass≤cap) (word : ElectionUEEBoundedBranchClassWords cap) :
    ((electionUEECappedMultiplicityVectorListing cap mass capBound).elements.map (fun counts=>counts.val word)).sum=
      ((finListing (mass+1)).elements.map (fun copies=>
        if 0<copies.val ∧ copies.val*electionUEEBranchClassWordWeight word.val≤mass
        then electionUEEOriginalRootedUnlabeledNumber (mass-copies.val*electionUEEBranchClassWordWeight word.val) else 0)).sum := by
  let listing:=electionUEECappedMultiplicityVectorListing cap mass capBound
  have each:∀ counts : ElectionUEEBranchCappedMultiplicityVectors cap mass,counts.val word=
      ((finListing (mass+1)).elements.map (fun copies=>if 0<copies.val ∧ copies.val≤counts.val word then 1 else 0)).sum:=
    fun counts=>election_UEE_ENTIRE_bounded_multiplicity_IS_SUM_of_ALL_positive_threshold_indicators mass (counts.val word)
      (election_UEE_ENTIRE_EVERY_capped_VECTOR_entry_IS_bounded_BY_exact_original_mass cap mass counts word)
  rw [congrArg List.sum (List.map_congr_left (fun counts _=>each counts)),sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro copies _
  by_cases positive:0<copies.val
  · have pointwise:∀ counts : ElectionUEEBranchCappedMultiplicityVectors cap mass,
        (if 0<copies.val ∧ copies.val≤counts.val word then 1 else 0)=(if copies.val≤counts.val word then 1 else 0):=by
      intro counts
      simp only [positive,true_and]
    rw [congrArg List.sum (List.map_congr_left (fun counts _=>pointwise counts))]
    have counted:=weighted_subtype_sum listing (fun counts=>copies.val≤counts.val word) (fun _=>1)
    rw [sum_map_constant,Nat.mul_one] at counted
    rw [←counted]
    have size: (subtypeListing listing (fun counts=>copies.val≤counts.val word)).elements.length=
        finiteCardinality ⟨subtypeListing listing (fun counts=>copies.val≤counts.val word)⟩:=
      (cardinality_from_listing _ _).symm
    rw [size]
    by_cases bounded:copies.val*electionUEEBranchClassWordWeight word.val≤mass
    · rw [ite_eq_left ⟨positive,bounded⟩]
      exact election_UEE_ENTIRE_original_A_multiplicity_threshold_count_IS_EXACT_smaller_original_A cap mass capBound word copies.val bounded
    · rw [ite_eq_right (by omega)]
      exact election_UEE_ENTIRE_original_A_multiplicity_threshold_count_IS_ZERO_above_total_mass cap mass capBound word copies.val (by omega)
  · have pointwise:∀ counts : ElectionUEEBranchCappedMultiplicityVectors cap mass,
        (if 0<copies.val ∧ copies.val≤counts.val word then 1 else 0)=0:=by
      intro counts
      simp only [positive,false_and,ite_false]
    rw [congrArg List.sum (List.map_congr_left (fun counts _=>pointwise counts)),sum_map_zero_weights,ite_eq_right (by omega)]

/-- ALL mass-position arithmetic marks of ALL genuine multiplicity
vectors. Each count is taken on the ENTIRE original graph-class stock. -/
theorem election_UEE_ENTIRE_original_ROOTED_A_mass_TIMES_count_IS_ALL_WORD_weighted_multiplicity_SUM
    (mass : Nat) : mass*electionUEEOriginalRootedUnlabeledNumber mass=
      ((electionUEEBoundedBranchWordsListing mass).elements.map (fun word=>
        electionUEEBranchClassWordWeight word.val*
          ((electionUEECappedMultiplicityVectorListing mass mass (Nat.le_refl mass)).elements.map (fun counts=>counts.val word)).sum)).sum := by
  let listing:=electionUEECappedMultiplicityVectorListing mass mass (Nat.le_refl mass)
  have size:listing.elements.length=electionUEEOriginalRootedUnlabeledNumber mass:=
    (cardinality_from_listing ⟨listing⟩ listing).symm.trans
      (election_UEE_ENTIRE_original_ROOTED_A_counts_ALL_exact_mass_VECTORS_at_EVERY_larger_cap mass mass (Nat.le_refl mass)).symm
  have total: (listing.elements.map (fun counts=>electionUEEBranchCappedMultiplicityMass mass counts.val)).sum=
      mass*electionUEEOriginalRootedUnlabeledNumber mass:=by
    rw [congrArg List.sum (List.map_congr_left (fun counts _=>counts.property)),sum_map_constant,size,Nat.mul_comm]
  rw [←total]
  change (listing.elements.map (fun counts=>((electionUEEBoundedBranchWordsListing mass).elements.map
    (fun word=>counts.val word*electionUEEBranchClassWordWeight word.val)).sum)).sum=_
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  rw [sum_map_mul_right_nat,Nat.mul_comm]

/-- Exact Euler copy-period identity, BEFORE regrouping grades and
divisors. Derived from both genuine global class inverses and deletion
of actual word multiplicities; no generating-function assumption. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_genuine_WORD_copy_PERIOD_EULER_identity
    (mass : Nat) : mass*electionUEEOriginalRootedUnlabeledNumber mass=
      ((electionUEEBoundedBranchWordsListing mass).elements.map (fun word=>
        electionUEEBranchClassWordWeight word.val*
          ((finListing (mass+1)).elements.map (fun copies=>
            if 0<copies.val ∧ copies.val*electionUEEBranchClassWordWeight word.val≤mass
            then electionUEEOriginalRootedUnlabeledNumber (mass-copies.val*electionUEEBranchClassWordWeight word.val) else 0)).sum)).sum := by
  rw [election_UEE_ENTIRE_original_ROOTED_A_mass_TIMES_count_IS_ALL_WORD_weighted_multiplicity_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  rw [election_UEE_ENTIRE_original_A_WORD_multiplicity_SUM_IS_ALL_copy_threshold_COUNTS]

noncomputable def electionUEEOriginalEulerCopyPeriodRow (mass grade : Nat) : Nat :=
  ((finListing (mass+1)).elements.map (fun copies=>
    if 0<copies.val ∧ copies.val*grade≤mass
    then electionUEEOriginalRootedUnlabeledNumber (mass-copies.val*grade) else 0)).sum

/-- EVERY actual word of grade d contributes equally, and their
number is the proved original S(d), not an assumed species count. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_original_S_graded_copy_PERIOD_EULER_identity
    (mass : Nat) : mass*electionUEEOriginalRootedUnlabeledNumber mass=
      ((finListing (mass+1)).elements.map (fun grade=>
        grade.val*electionUEEOriginalBranchUnlabeledNumber grade.val*electionUEEOriginalEulerCopyPeriodRow mass grade.val)).sum := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_genuine_WORD_copy_PERIOD_EULER_identity]
  let listing:=sigmaListing (finListing (mass+1)) (fun k=>electionUEENonemptyChildWordsListing k.val)
  have moved:=weighted_sum_relabel (electionUEEBoundedBranchWordsListing mass) listing
    (electionUEEBoundedBranchGradeLabels mass)
    (fun word=>electionUEEBranchClassWordWeight word.val*electionUEEOriginalEulerCopyPeriodRow mass (electionUEEBranchClassWordWeight word.val))
    (fun entry=>entry.fst.val*electionUEEOriginalEulerCopyPeriodRow mass entry.fst.val) (fun _=>rfl)
  refine moved.trans ?_
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro grade _
  change (((electionUEENonemptyChildWordsListing grade.val).elements.map
    (fun _=>grade.val*electionUEEOriginalEulerCopyPeriodRow mass grade.val)).sum)=_
  rw [sum_map_constant]
  have size:(electionUEENonemptyChildWordsListing grade.val).elements.length=electionUEEOriginalBranchUnlabeledNumber grade.val:=
    (cardinality_from_listing ⟨electionUEENonemptyChildWordsListing grade.val⟩ _).symm.trans
      (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count grade.val).symm
  rw [size,←Nat.mul_assoc,Nat.mul_comm (electionUEEOriginalBranchUnlabeledNumber grade.val) grade.val]

abbrev ElectionUEEPositiveCopyPairs (mass : Nat) :=
  {pair : Fin (mass+1)×Fin (mass+1)//0<pair.fst.val ∧ 0<pair.snd.val ∧ pair.snd.val*pair.fst.val≤mass}

noncomputable def electionUEEPositiveCopyPairListing (mass : Nat) : FiniteListing (ElectionUEEPositiveCopyPairs mass) :=
  subtypeListing (productListing (finListing (mass+1)) (finListing (mass+1))) _

def electionUEEPositiveCopyProductLabels (mass : Nat) :
    LabelIso (ElectionUEEPositiveCopyPairs mass) (BoundedPositiveProductPair mass) where
  forward pair:=⟨(⟨pair.val.fst.val-1,by have property:=pair.property;have bound:=pair.val.fst.isLt;omega⟩,
    ⟨pair.val.snd.val-1,by have property:=pair.property;have bound:=pair.val.snd.isLt;omega⟩),by
      change (pair.val.fst.val-1+1)*(pair.val.snd.val-1+1)≤mass
      have first:pair.val.fst.val-1+1=pair.val.fst.val:=by have property:=pair.property;omega
      have second:pair.val.snd.val-1+1=pair.val.snd.val:=by have property:=pair.property;omega
      rw [first,second,Nat.mul_comm]
      exact pair.property.2.2⟩
  backward pair:=⟨(⟨pair.val.fst.val+1,by have bound:=pair.val.fst.isLt;omega⟩,
    ⟨pair.val.snd.val+1,by have bound:=pair.val.snd.isLt;omega⟩),by
      change 0<pair.val.fst.val+1 ∧ 0<pair.val.snd.val+1 ∧ (pair.val.snd.val+1)*(pair.val.fst.val+1)≤mass
      exact ⟨by omega,by omega,by rw [Nat.mul_comm];exact pair.property⟩⟩
  left_inverse pair:=by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change pair.val.fst.val-1+1=pair.val.fst.val
      have property:=pair.property
      omega
    · apply Fin.ext
      change pair.val.snd.val-1+1=pair.val.snd.val
      have property:=pair.property
      omega
  right_inverse pair:=Subtype.ext (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))

theorem election_UEE_ENTIRE_original_S_copy_PERIOD_sum_IS_ALL_bounded_positive_PRODUCT_pairs
    (mass : Nat) :
    ((finListing (mass+1)).elements.map (fun grade=>
      grade.val*electionUEEOriginalBranchUnlabeledNumber grade.val*electionUEEOriginalEulerCopyPeriodRow mass grade.val)).sum=
      ((electionUEEPositiveCopyPairListing mass).elements.map (fun pair=>
        pair.val.fst.val*electionUEEOriginalBranchUnlabeledNumber pair.val.fst.val*
          electionUEEOriginalRootedUnlabeledNumber (mass-pair.val.snd.val*pair.val.fst.val))).sum := by
  rw [electionUEEPositiveCopyPairListing,
    weighted_subtype_sum (productListing (finListing (mass+1)) (finListing (mass+1)))
      (fun pair : Fin (mass+1)×Fin (mass+1)=>0<pair.fst.val ∧ 0<pair.snd.val ∧ pair.snd.val*pair.fst.val≤mass)
      (fun pair=>pair.fst.val*electionUEEOriginalBranchUnlabeledNumber pair.fst.val*
        electionUEEOriginalRootedUnlabeledNumber (mass-pair.snd.val*pair.fst.val)),weighted_product_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro grade _
  rw [electionUEEOriginalEulerCopyPeriodRow,←sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro copies _
  change grade.val*electionUEEOriginalBranchUnlabeledNumber grade.val*
      (if 0<copies.val ∧ copies.val*grade.val≤mass then electionUEEOriginalRootedUnlabeledNumber (mass-copies.val*grade.val) else 0)=
    (if 0<grade.val ∧ 0<copies.val ∧ copies.val*grade.val≤mass then
      grade.val*electionUEEOriginalBranchUnlabeledNumber grade.val*electionUEEOriginalRootedUnlabeledNumber (mass-copies.val*grade.val) else 0)
  by_cases gradePositive:0<grade.val
  · by_cases allowed:0<copies.val ∧ copies.val*grade.val≤mass
    · rw [ite_eq_left allowed,ite_eq_left ⟨gradePositive,allowed⟩]
    · rw [ite_eq_right allowed,ite_eq_right (by omega),Nat.mul_zero]
  · have zero:grade.val=0:=by omega
    simp only [zero,Nat.zero_mul,ite_self]

theorem election_UEE_ENTIRE_original_S_copy_PERIOD_sum_IS_ALL_actual_DIVISOR_pairs
    (mass : Nat) :
    ((electionUEEPositiveCopyPairListing mass).elements.map (fun pair=>
      pair.val.fst.val*electionUEEOriginalBranchUnlabeledNumber pair.val.fst.val*
        electionUEEOriginalRootedUnlabeledNumber (mass-pair.val.snd.val*pair.val.fst.val))).sum=
      ((boundedPositiveDivisorPairListing mass).elements.map (fun pair=>
        (pair.val.snd.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.val.snd.val+1)*
          electionUEEOriginalRootedUnlabeledNumber (mass-(pair.val.fst.val+1)))).sum := by
  have first:=weighted_sum_relabel (boundedPositiveProductPairListing mass) (electionUEEPositiveCopyPairListing mass)
    (electionUEEPositiveCopyProductLabels mass).symm
    (fun pair=>(pair.val.fst.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.val.fst.val+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(pair.val.snd.val+1)*(pair.val.fst.val+1)))
    (fun pair=>pair.val.fst.val*electionUEEOriginalBranchUnlabeledNumber pair.val.fst.val*
      electionUEEOriginalRootedUnlabeledNumber (mass-pair.val.snd.val*pair.val.fst.val)) (fun _=>rfl)
  refine first.symm.trans ?_
  apply weighted_sum_relabel _ _ (positiveProductDivisorLabels mass)
  intro pair
  change (pair.val.fst.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.val.fst.val+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(pair.val.snd.val+1)*(pair.val.fst.val+1))=
    (pair.val.fst.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.val.fst.val+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-((positiveProductToDivisor mass pair).val.fst.val+1))
  rw [positive_product_divisor_first_value,Nat.mul_comm (pair.val.snd.val+1) (pair.val.fst.val+1)]

noncomputable def electionUEEOriginalEulerDivisorCoefficient (degree : Nat) : Nat :=
  NatPrefixSum degree (fun divisor=>
    if divisor+1∣degree then (divisor+1)*electionUEEOriginalBranchUnlabeledNumber (divisor+1) else 0)

theorem election_UEE_ENTIRE_original_S_DIVISOR_pair_sum_IS_EXACT_EULER_convolution
    (mass : Nat) :
    ((boundedPositiveDivisorPairListing mass).elements.map (fun pair=>
      (pair.val.snd.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.val.snd.val+1)*
        electionUEEOriginalRootedUnlabeledNumber (mass-(pair.val.fst.val+1)))).sum=
      NatPrefixSum mass (fun degree=>electionUEEOriginalEulerDivisorCoefficient (degree+1)*
        electionUEEOriginalRootedUnlabeledNumber (mass-(degree+1))) := by
  rw [boundedPositiveDivisorPairListing,
    weighted_subtype_sum (productListing (finListing mass) (finListing mass))
      (fun pair : Fin mass×Fin mass=>pair.snd.val+1∣pair.fst.val+1)
      (fun pair=>(pair.snd.val+1)*electionUEEOriginalBranchUnlabeledNumber (pair.snd.val+1)*
        electionUEEOriginalRootedUnlabeledNumber (mass-(pair.fst.val+1))),weighted_product_sum]
  change NatPrefixSum mass (fun degree=>NatPrefixSum mass (fun divisor=>
    if divisor+1∣degree+1 then (divisor+1)*electionUEEOriginalBranchUnlabeledNumber (divisor+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(degree+1)) else 0))=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro degree _
  dsimp only
  have truncate:=nat_prefix_sum_truncate (fun divisor=>
    if divisor+1∣degree.val+1 then (divisor+1)*electionUEEOriginalBranchUnlabeledNumber (divisor+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(degree.val+1)) else 0) (degree.val+1) mass (by have bound:=degree.isLt;omega) (by
        intro divisor lower _
        apply ite_eq_right
        intro divides
        have bound:=Nat.le_of_dvd (Nat.zero_lt_succ degree.val) divides
        omega)
  rw [truncate]
  change ((finListing (degree.val+1)).elements.map (fun divisor=>
    if divisor.val+1∣degree.val+1 then (divisor.val+1)*electionUEEOriginalBranchUnlabeledNumber (divisor.val+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(degree.val+1)) else 0)).sum=_
  have each:∀ divisor : Fin (degree.val+1),
    (if divisor.val+1∣degree.val+1 then (divisor.val+1)*electionUEEOriginalBranchUnlabeledNumber (divisor.val+1)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(degree.val+1)) else 0)=
    (if divisor.val+1∣degree.val+1 then (divisor.val+1)*electionUEEOriginalBranchUnlabeledNumber (divisor.val+1) else 0)*
      electionUEEOriginalRootedUnlabeledNumber (mass-(degree.val+1)):=by
    intro divisor
    by_cases divides:divisor.val+1∣degree.val+1 <;> simp only [divides,ite_true,ite_false,Nat.zero_mul]
  rw [congrArg List.sum (List.map_congr_left (fun divisor _=>each divisor)),sum_map_mul_right_nat]
  rfl

/-- The ALL-order Euler coefficient identity for the ORIGINAL rooted
UEE count and ORIGINAL branch count. Every class, word multiplicity,
copy threshold, physical population, and positive divisor is derived. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_original_BRANCH_S_DIVISOR_EULER_recurrence
    (mass : Nat) : mass*electionUEEOriginalRootedUnlabeledNumber mass=
      NatPrefixSum mass (fun degree=>electionUEEOriginalEulerDivisorCoefficient (degree+1)*
        electionUEEOriginalRootedUnlabeledNumber (mass-(degree+1))) := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_original_S_graded_copy_PERIOD_EULER_identity,
    election_UEE_ENTIRE_original_S_copy_PERIOD_sum_IS_ALL_bounded_positive_PRODUCT_pairs,
    election_UEE_ENTIRE_original_S_copy_PERIOD_sum_IS_ALL_actual_DIVISOR_pairs,
    election_UEE_ENTIRE_original_S_DIVISOR_pair_sum_IS_EXACT_EULER_convolution]

end


section
open Classical

abbrev ElectionUEEPositiveDivisors (degree : Nat) := {d : Fin degree//d.val+1∣degree}

noncomputable def electionUEEPositiveDivisorListing (degree : Nat) : FiniteListing (ElectionUEEPositiveDivisors degree) :=
  subtypeListing (finListing degree) _

def electionUEEPositiveDivisorComplement (degree : Nat) (positive : 0<degree)
    (d : ElectionUEEPositiveDivisors degree) : ElectionUEEPositiveDivisors degree :=
  let q:=degree/(d.val.val+1)
  have qPositive:0<q:=mobius_trial_division_positive degree (d.val.val+1) positive d.property
  have qBound:q≤degree:=Nat.div_le_self degree (d.val.val+1)
  ⟨⟨q-1,by omega⟩,by
    change q-1+1∣degree
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.div_dvd_of_dvd d.property⟩

theorem election_UEE_ENTIRE_positive_DIVISOR_complement_recovers_EXACT_quotient
    (degree : Nat) (positive : 0<degree) (d : ElectionUEEPositiveDivisors degree) :
    (electionUEEPositiveDivisorComplement degree positive d).val.val+1=degree/(d.val.val+1) := by
  have qPositive:=mobius_trial_division_positive degree (d.val.val+1) positive d.property
  change degree/(d.val.val+1)-1+1=degree/(d.val.val+1)
  omega

theorem election_UEE_ENTIRE_positive_DIVISOR_complement_IS_complete_involution
    (degree : Nat) (positive : 0<degree) (d : ElectionUEEPositiveDivisors degree) :
    electionUEEPositiveDivisorComplement degree positive (electionUEEPositiveDivisorComplement degree positive d)=d := by
  have qPositive:=mobius_trial_division_positive degree (d.val.val+1) positive d.property
  have product:(degree/(d.val.val+1))*(d.val.val+1)=degree:=Nat.div_mul_cancel d.property
  have quotient:degree/(degree/(d.val.val+1))=d.val.val+1:=by
    calc
      degree/(degree/(d.val.val+1))=((degree/(d.val.val+1))*(d.val.val+1))/(degree/(d.val.val+1)):=
        congrArg (fun value=>value/(degree/(d.val.val+1))) product.symm
      _=d.val.val+1:=Nat.mul_div_cancel_left _ qPositive
  have twice:=election_UEE_ENTIRE_positive_DIVISOR_complement_recovers_EXACT_quotient degree positive
    (electionUEEPositiveDivisorComplement degree positive d)
  have inner:=election_UEE_ENTIRE_positive_DIVISOR_complement_recovers_EXACT_quotient degree positive d
  have denominator:(degree/((electionUEEPositiveDivisorComplement degree positive d).val.val+1))=d.val.val+1:=
    (congrArg (fun value=>degree/value) inner).trans quotient
  have both:=twice.trans denominator
  apply Subtype.ext
  apply Fin.ext
  omega

def electionUEEPositiveDivisorComplementLabels (degree : Nat) (positive : 0<degree) :
    LabelIso (ElectionUEEPositiveDivisors degree) (ElectionUEEPositiveDivisors degree) where
  forward:=electionUEEPositiveDivisorComplement degree positive
  backward:=electionUEEPositiveDivisorComplement degree positive
  left_inverse:=election_UEE_ENTIRE_positive_DIVISOR_complement_IS_complete_involution degree positive
  right_inverse:=election_UEE_ENTIRE_positive_DIVISOR_complement_IS_complete_involution degree positive

theorem election_UEE_ENTIRE_positive_DIVISOR_reciprocal_gives_EXACT_rational_quotient
    (degree divisor : Nat) (positive : 0<divisor) (divides : divisor∣degree) :
    (degree : Rat)*mkRat 1 divisor=((degree/divisor : Nat) : Rat) := by
  have product:degree/divisor*divisor=degree:=Nat.div_mul_cancel divides
  calc
    (degree : Rat)*mkRat 1 divisor=(((degree/divisor : Nat) : Rat)*(divisor : Rat))*mkRat 1 divisor:=by
      rw [←Rat.natCast_mul,product]
    _=((degree/divisor : Nat) : Rat)*((divisor : Rat)*mkRat 1 divisor):=Rat.mul_assoc _ _ _
    _=((degree/divisor : Nat) : Rat):=by
      rw [Rat.mul_comm (divisor : Rat) (mkRat 1 divisor),rational_reciprocal_nat_cancel divisor positive,Rat.mul_one]

/-- Complete divisor reindexing of the ACTUAL exp/Adams exponent.
No integrality, nonnegativity or finite-prefix premise is required. -/
theorem election_UEE_ENTIRE_rational_EULER_LOG_TRACE_derivative_IS_ALL_positive_DIVISOR_weighted_content
    (content : RationalSeries) (degree : Nat) :
    (degree : Rat)*rationalEulerLogTrace content degree=
      RatPrefixSum degree (fun divisor=>if divisor+1∣degree then (divisor+1 : Nat)*content (divisor+1) else 0) := by
  by_cases positive:0<degree
  · let listing:=electionUEEPositiveDivisorListing degree
    have expanded:(degree : Rat)*rationalEulerLogTrace content degree=
        (listing.elements.map (fun d=>((degree/(d.val.val+1) : Nat) : Rat)*content (degree/(d.val.val+1)))).sum:=by
      change (degree : Rat)*((finListing degree).elements.map (fun d=>
        if degree%(d.val+1)=0 then mkRat 1 (d.val+1)*content (degree/(d.val+1)) else 0)).sum=_
      dsimp only [listing,electionUEEPositiveDivisorListing]
      rw [←election_sparse_rational_ENTIRE_sum_mul_left,
        weighted_subtype_sum_rational (finListing degree) (fun d=>d.val+1∣degree)
          (fun d=>((degree/(d.val+1) : Nat) : Rat)*content (degree/(d.val+1)))]
      apply congrArg List.sum
      apply List.map_congr_left
      intro d _
      by_cases divides:d.val+1∣degree
      · have remainder:degree%(d.val+1)=0:=Nat.mod_eq_zero_of_dvd divides
        rw [ite_eq_left remainder,ite_eq_left divides,←Rat.mul_assoc,
          election_UEE_ENTIRE_positive_DIVISOR_reciprocal_gives_EXACT_rational_quotient degree (d.val+1) (by omega) divides]
      · have remainder:degree%(d.val+1)≠0:=fun same=>divides (Nat.dvd_of_mod_eq_zero same)
        rw [ite_eq_right remainder,ite_eq_right divides,Rat.mul_zero]
    have moved:=weighted_sum_relabel_rational listing listing (electionUEEPositiveDivisorComplementLabels degree positive)
      (fun d=>((degree/(d.val.val+1) : Nat) : Rat)*content (degree/(d.val.val+1)))
      (fun d=>(d.val.val+1 : Nat)*content (d.val.val+1)) (by
        intro d
        change ((degree/(d.val.val+1) : Nat) : Rat)*content (degree/(d.val.val+1))=
          ((electionUEEPositiveDivisorComplement degree positive d).val.val+1 : Nat)*
            content ((electionUEEPositiveDivisorComplement degree positive d).val.val+1)
        rw [election_UEE_ENTIRE_positive_DIVISOR_complement_recovers_EXACT_quotient])
    exact expanded.trans (moved.trans (weighted_subtype_sum_rational (finListing degree) (fun d=>d.val+1∣degree)
      (fun d=>(d.val+1 : Nat)*content (d.val+1))))
  · have zero:degree=0:=by omega
    subst degree
    change (0 : Rat)*0=0
    exact Rat.zero_mul 0

theorem election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL (items : List Nat) :
    (items.sum : Rat)=(items.map (fun n : Nat=>(n : Rat))).sum := by
  induction items with
  | nil=>rfl
  | cons n rest ih=>simp only [List.sum_cons,List.map_cons,Rat.natCast_add,ih]

noncomputable def electionUEEOriginalRootedRationalSeries : RationalSeries :=
  fun n=>(electionUEEOriginalRootedUnlabeledNumber n : Rat)

noncomputable def electionUEEOriginalBranchRationalSeries : RationalSeries :=
  fun n=>(electionUEEOriginalBranchUnlabeledNumber n : Rat)

noncomputable def electionUEEOriginalWordRationalSeries : RationalSeries :=
  fun n=>(electionUEEAllChildWordNumber n : Rat)

theorem election_UEE_ENTIRE_original_BRANCH_EULER_LOG_TRACE_derivative_IS_genuine_DIVISOR_coefficient
    (degree : Nat) :
    (degree : Rat)*rationalEulerLogTrace electionUEEOriginalBranchRationalSeries degree=
      (electionUEEOriginalEulerDivisorCoefficient degree : Rat) := by
  rw [election_UEE_ENTIRE_rational_EULER_LOG_TRACE_derivative_IS_ALL_positive_DIVISOR_weighted_content,
    electionUEEOriginalEulerDivisorCoefficient,NatPrefixSum,election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  by_cases divides:d.val+1∣degree <;> simp only [divides,ite_true,ite_false,Rat.natCast_ofNat,Rat.natCast_mul,electionUEEOriginalBranchRationalSeries]

theorem election_UEE_ENTIRE_original_ROOTED_A_rational_series_satisfies_genuine_EULER_differential_equation :
    rationalSeriesDerivative electionUEEOriginalRootedRationalSeries=
      rationalSeriesProduct (rationalSeriesDerivative (rationalEulerLogTrace electionUEEOriginalBranchRationalSeries))
        electionUEEOriginalRootedRationalSeries := by
  funext n
  have counted:=congrArg (fun value : Nat=>(value : Rat))
    (election_UEE_ENTIRE_ALL_ORDER_original_ROOTED_A_satisfies_original_BRANCH_S_DIVISOR_EULER_recurrence (n+1))
  simp only [NatPrefixSum,election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map,Function.comp_def,Rat.natCast_mul,Nat.add_sub_add_right] at counted
  refine counted.trans ?_
  change (((finListing (n+1)).elements.map (fun d=>(electionUEEOriginalEulerDivisorCoefficient (d.val+1) : Rat)*
      electionUEEOriginalRootedRationalSeries (n-d.val))).sum)=
    (((finListing (n+1)).elements.map (fun d=>(d.val+1 : Nat)*
      rationalEulerLogTrace electionUEEOriginalBranchRationalSeries (d.val+1)*electionUEEOriginalRootedRationalSeries (n-d.val))).sum)
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [election_UEE_ENTIRE_original_BRANCH_EULER_LOG_TRACE_derivative_IS_genuine_DIVISOR_coefficient]

/-- Genuine original ALL-order rooted MSET equation with the actual
exp/Adams series, derived from complete physical class counting. -/
theorem election_UEE_ENTIRE_original_ROOTED_graph_count_series_IS_actual_EULER_exp_ADAMS_of_original_BRANCH_series :
    electionUEEOriginalRootedRationalSeries=rationalEulerSeries electionUEEOriginalBranchRationalSeries := by
  apply rational_exp_unique
  · change (electionUEEOriginalRootedUnlabeledNumber 0 : Rat)=1
    rw [election_UEE_ENTIRE_original_ROOTED_unlabeled_ZERO_private_count_IS_ONE]
    rfl
  · exact election_UEE_ENTIRE_original_ROOTED_A_rational_series_satisfies_genuine_EULER_differential_equation

def electionUEERootedOneMinusShift (rooted : RationalSeries) : RationalSeries
  | 0=>1
  | n+1=> -rooted n

def electionUEERootedWordFactor (rooted : RationalSeries) : RationalSeries :=
  rationalUnitQuotient (electionUEERootedOneMinusShift rooted) rationalSeriesOne

def electionUEERootedBranchOperator (rooted : RationalSeries) : RationalSeries :=
  rationalSeriesProduct (rationalSeriesShift rooted) (electionUEERootedWordFactor rooted)

def electionUEERootedMsetSequenceOperator (rooted : RationalSeries) : RationalSeries :=
  rationalEulerSeries (electionUEERootedBranchOperator rooted)

theorem election_UEE_ENTIRE_rooted_one_minus_SHIFT_denominator_IS_literal_ONE_MINUS_xA
    (rooted : RationalSeries) : electionUEERootedOneMinusShift rooted=
      fun n=>rationalSeriesOne n-rationalSeriesShift rooted n := by
  funext n
  cases n with
  | zero=>
    change (1 : Rat)=1-0
    rw [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]
  | succ n=>
    change -rooted n=(if n+1=0 then 1 else 0)-rooted n
    rw [ite_eq_right (by omega),Rat.sub_eq_add_neg,Rat.zero_add]

theorem election_UEE_ENTIRE_original_ALL_WORD_rational_series_satisfies_exact_ROOTED_inverse_convolution
    (n : Nat) : electionUEEOriginalWordRationalSeries (n+1)=
      ((finListing (n+1)).elements.map (fun i=>electionUEEOriginalRootedRationalSeries i.val*
        electionUEEOriginalWordRationalSeries (n-i.val))).sum := by
  have counted:=congrArg (fun value : Nat=>(value : Rat))
    (election_UEE_ENTIRE_ALL_ORDER_actual_WORD_inverse_recurrence_and_original_BRANCH_positive_coefficients.2.2.2 n)
  simpa only [election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map,Function.comp_def,Rat.natCast_mul,electionUEEOriginalWordRationalSeries,electionUEEOriginalRootedRationalSeries] using counted

theorem election_UEE_ENTIRE_original_ALL_WORD_rational_series_IS_complete_UNIT_inverse_of_ONE_MINUS_xA :
    rationalSeriesProduct (electionUEERootedOneMinusShift electionUEEOriginalRootedRationalSeries)
      electionUEEOriginalWordRationalSeries=rationalSeriesOne := by
  funext n
  cases n with
  | zero=>
    change 1*(electionUEEAllChildWordNumber 0 : Rat)+0=1
    rw [election_UEE_ENTIRE_ALL_child_WORD_count_ZERO_degree_IS_ONE]
    simp only [Rat.natCast_ofNat,Rat.one_mul,Rat.add_zero]
  | succ n=>
    rw [rational_unit_product_next _ _ rfl]
    change electionUEEOriginalWordRationalSeries (n+1)+
      ((List.finRange (n+1)).map (fun i=> -electionUEEOriginalRootedRationalSeries i.val*
        electionUEEOriginalWordRationalSeries (n-i.val))).sum=0
    have negative: ((List.finRange (n+1)).map (fun i=> -electionUEEOriginalRootedRationalSeries i.val*
        electionUEEOriginalWordRationalSeries (n-i.val))).sum=
      -((List.finRange (n+1)).map (fun i=>electionUEEOriginalRootedRationalSeries i.val*
        electionUEEOriginalWordRationalSeries (n-i.val))).sum:=by
      simp only [Rat.neg_mul]
      have sums:∀ items : List (Fin (n+1)),(items.map (fun i=> -(electionUEEOriginalRootedRationalSeries i.val*
          electionUEEOriginalWordRationalSeries (n-i.val)))).sum=
        -(items.map (fun i=>electionUEEOriginalRootedRationalSeries i.val*electionUEEOriginalWordRationalSeries (n-i.val))).sum:=by
        intro items
        induction items with
        | nil=>exact Rat.neg_zero.symm
        | cons i rest ih=>simp only [List.map_cons,List.sum_cons,ih,Rat.neg_add]
      exact sums _
    rw [negative,election_UEE_ENTIRE_original_ALL_WORD_rational_series_satisfies_exact_ROOTED_inverse_convolution]
    change ((List.finRange (n+1)).map (fun i=>electionUEEOriginalRootedRationalSeries i.val*
      electionUEEOriginalWordRationalSeries (n-i.val))).sum+
      -((List.finRange (n+1)).map (fun i=>electionUEEOriginalRootedRationalSeries i.val*
      electionUEEOriginalWordRationalSeries (n-i.val))).sum=0
    exact Rat.add_neg_cancel _

theorem election_UEE_ENTIRE_original_ALL_WORD_rational_series_IS_genuine_ONE_over_ONE_MINUS_xA :
    electionUEEOriginalWordRationalSeries=electionUEERootedWordFactor electionUEEOriginalRootedRationalSeries :=
  rational_unit_quotient_unique _ _ _ rfl
    election_UEE_ENTIRE_original_ALL_WORD_rational_series_IS_complete_UNIT_inverse_of_ONE_MINUS_xA

theorem election_UEE_ENTIRE_original_BRANCH_rational_series_IS_actual_xA_TIMES_ALL_WORD_series :
    electionUEEOriginalBranchRationalSeries=
      rationalSeriesProduct (rationalSeriesShift electionUEEOriginalRootedRationalSeries) electionUEEOriginalWordRationalSeries := by
  funext n
  cases n with
  | zero=>
    change (electionUEEOriginalBranchUnlabeledNumber 0 : Rat)=0*(electionUEEAllChildWordNumber 0 : Rat)+0
    rw [election_UEE_ENTIRE_original_BRANCH_and_NONEMPTY_WORD_zero_degree_counts_ARE_ZERO.1]
    simp only [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
  | succ n=>
    have counted:=congrArg (fun value : Nat=>(value : Rat))
      (election_UEE_ENTIRE_ALL_ORDER_original_BRANCH_count_IS_original_ROOTED_count_TIMES_remaining_WORD_convolution n)
    simp only [election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map,Function.comp_def,Rat.natCast_mul] at counted
    refine counted.trans ?_
    rw [rationalSeriesProduct,List.finRange_succ]
    simp only [List.map_cons,List.sum_cons,rationalSeriesShift,Fin.val_zero,Rat.zero_mul,Rat.zero_add,
      List.map_map,Function.comp_def,Fin.val_succ,Nat.add_sub_add_right,electionUEEOriginalRootedRationalSeries,electionUEEOriginalWordRationalSeries,finListing]

/-- The exact displayed nonempty-sequence fraction S=xA/(1-xA),
with both numerator and denominator tied to genuine original counts. -/
theorem election_UEE_ENTIRE_original_BRANCH_rational_series_IS_genuine_xA_over_ONE_MINUS_xA :
    electionUEEOriginalBranchRationalSeries=electionUEERootedBranchOperator electionUEEOriginalRootedRationalSeries := by
  rw [election_UEE_ENTIRE_original_BRANCH_rational_series_IS_actual_xA_TIMES_ALL_WORD_series,
    election_UEE_ENTIRE_original_ALL_WORD_rational_series_IS_genuine_ONE_over_ONE_MINUS_xA]
  rfl

/-- Original physical graph counting yields the WHOLE displayed
rooted equation A=MSET(xA/(1-xA)) over rational formal series. -/
theorem election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point :
    electionUEEOriginalRootedRationalSeries=electionUEERootedMsetSequenceOperator electionUEEOriginalRootedRationalSeries := by
  change electionUEEOriginalRootedRationalSeries=rationalEulerSeries
    (electionUEERootedBranchOperator electionUEEOriginalRootedRationalSeries)
  exact election_UEE_ENTIRE_original_ROOTED_graph_count_series_IS_actual_EULER_exp_ADAMS_of_original_BRANCH_series.trans
    (congrArg rationalEulerSeries election_UEE_ENTIRE_original_BRANCH_rational_series_IS_genuine_xA_over_ONE_MINUS_xA)

theorem election_UEE_ENTIRE_rational_UNIT_quotient_preserves_ALL_required_input_coefficients
    (degree : Nat) (firstDenominator secondDenominator firstNumerator secondNumerator : RationalSeries)
    (sameDenominator : RationalSeriesAgreeThrough degree firstDenominator secondDenominator)
    (sameNumerator : RationalSeriesAgreeThrough degree firstNumerator secondNumerator) :
    rationalUnitQuotient firstDenominator firstNumerator degree=
      rationalUnitQuotient secondDenominator secondNumerator degree := by
  induction degree using Nat.strongRecOn with
  | ind degree ih=>
    cases degree with
    | zero=>simpa only [rationalUnitQuotient] using sameNumerator 0 (Nat.le_refl 0)
    | succ n=>
      rw [rationalUnitQuotient,rationalUnitQuotient,sameNumerator (n+1) (Nat.le_refl _)]
      apply congrArg (fun total : Rat=>secondNumerator (n+1)-total)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [sameDenominator (i.val+1) (by omega),ih (n-i.val) (by omega)
        (fun j bound=>sameDenominator j (by omega)) (fun j bound=>sameNumerator j (by omega))]

theorem election_UEE_ENTIRE_arbitrary_ROOTED_series_agreement_forces_ONE_MORE_BRANCH_coefficient
    (degree : Nat) (first second : RationalSeries) (same : RationalSeriesAgreeThrough degree first second) :
    RationalSeriesAgreeThrough (degree+1) (electionUEERootedBranchOperator first) (electionUEERootedBranchOperator second) := by
  have shifted:RationalSeriesAgreeThrough (degree+1) (rationalSeriesShift first) (rationalSeriesShift second):=by
    intro row bounded
    cases row with
    | zero=>rfl
    | succ row=>exact same row (by omega)
  have denominators:RationalSeriesAgreeThrough (degree+1) (electionUEERootedOneMinusShift first) (electionUEERootedOneMinusShift second):=by
    intro row bounded
    cases row with
    | zero=>rfl
    | succ row=>exact congrArg Neg.neg (same row (by omega))
  have factors:RationalSeriesAgreeThrough (degree+1) (electionUEERootedWordFactor first) (electionUEERootedWordFactor second):=by
    intro row bounded
    exact election_UEE_ENTIRE_rational_UNIT_quotient_preserves_ALL_required_input_coefficients row _ _ _ _
      (fun i within=>denominators i (by omega)) (fun _ _=>rfl)
  intro row bounded
  exact rational_product_prefix_congr row _ _ _ _
    (fun i within=>shifted i (by omega)) (fun i within=>factors i (by omega))

theorem election_UEE_ENTIRE_actual_EULER_LOG_TRACE_preserves_ALL_required_content_coefficients
    (degree : Nat) (first second : RationalSeries) (same : RationalSeriesAgreeThrough degree first second) :
    RationalSeriesAgreeThrough degree (rationalEulerLogTrace first) (rationalEulerLogTrace second) := by
  intro row bounded
  unfold rationalEulerLogTrace rationalDivisorTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [same (row/(i.val+1)) (Nat.le_trans (Nat.div_le_self _ _) bounded)]

/-- The genuine rooted exp/Adams-SEQUENCE operator gains ONE full
coefficient, for ARBITRARY rational series, with no integer, grammar,
realizability or finite-prefix-candidate restriction. -/
theorem election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_IS_strictly_coefficient_CONTRACTIVE
    (degree : Nat) (first second : RationalSeries) (same : RationalSeriesAgreeThrough degree first second) :
    RationalSeriesAgreeThrough (degree+1) (electionUEERootedMsetSequenceOperator first) (electionUEERootedMsetSequenceOperator second) := by
  have branches:=election_UEE_ENTIRE_arbitrary_ROOTED_series_agreement_forces_ONE_MORE_BRANCH_coefficient degree first second same
  have exponents:=election_UEE_ENTIRE_actual_EULER_LOG_TRACE_preserves_ALL_required_content_coefficients (degree+1) _ _ branches
  intro row bounded
  exact rational_exp_prefix row _ _ (fun i within=>exponents i (by omega))

theorem election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_has_FORCED_constant_ONE
    (rooted : RationalSeries) : electionUEERootedMsetSequenceOperator rooted 0=1 :=
  rational_exp_zero _

/-- The displayed rooted equation determines EVERY coefficient among
ALL rational formal series. The solution is the actual original graph
count series, not a separately defined recursion or finite sample. -/
theorem election_UEE_ENTIRE_original_ROOTED_MSET_SEQUENCE_fixed_point_IS_UNIQUE_among_ALL_rational_series
    (candidate : RationalSeries) (fixed : candidate=electionUEERootedMsetSequenceOperator candidate) :
    candidate=electionUEEOriginalRootedRationalSeries := by
  funext degree
  induction degree using Nat.strongRecOn with
  | ind degree ih=>
    cases degree with
    | zero=>
      have first: candidate 0=1:=(congrFun fixed 0).trans
        (election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_has_FORCED_constant_ONE candidate)
      have actual:electionUEEOriginalRootedRationalSeries 0=1:=by
        change (electionUEEOriginalRootedUnlabeledNumber 0 : Rat)=1
        rw [election_UEE_ENTIRE_original_ROOTED_unlabeled_ZERO_private_count_IS_ONE]
        rfl
      exact first.trans actual.symm
    | succ n=>
      have initialAgreement:RationalSeriesAgreeThrough n candidate electionUEEOriginalRootedRationalSeries:=
        fun i bounded=>ih i (by omega)
      have next:=election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_IS_strictly_coefficient_CONTRACTIVE n _ _ initialAgreement
      exact (congrFun fixed (n+1)).trans ((next (n+1) (Nat.le_refl _)).trans
        (congrFun election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point (n+1)).symm)

def electionUEERootedSeriesIterate (initial : RationalSeries) : Nat→RationalSeries
  | 0=>initial
  | rounds+1=>electionUEERootedMsetSequenceOperator (electionUEERootedSeriesIterate initial rounds)

/-- The source's N+1 WHOLE updates determine ALL requested coefficients
through N, from ANY initial series. This is an ALL-bound theorem about
the genuine original counts; literal vector/cache joins remain separate. -/
theorem election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_updates_recover_ALL_original_coefficients_through_EVERY_N
    (bound : Nat) (initial : RationalSeries) : RationalSeriesAgreeThrough bound
      (electionUEERootedSeriesIterate initial (bound+1)) electionUEEOriginalRootedRationalSeries := by
  induction bound with
  | zero=>
    intro row bounded
    have zero:row=0:=by omega
    subst row
    exact (election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_has_FORCED_constant_ONE initial).trans
      (congrFun election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point 0 |>.trans
        (election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_has_FORCED_constant_ONE _)).symm
  | succ bound ih=>
    have next:=election_UEE_ENTIRE_WHOLE_ROOTED_MSET_SEQUENCE_operator_IS_strictly_coefficient_CONTRACTIVE bound _ _ ih
    intro row bounded
    exact (next row bounded).trans
      (congrFun election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point row).symm

noncomputable def electionUEEOriginalChildRationalSeries : RationalSeries :=
  fun n=>(electionUEEActualGradedChildNumber n : Rat)

/-- The displayed B=xA is the ACTUAL full graded rooted-child stock,
with its root included, not a new formal coefficient definition. -/
theorem election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA :
    electionUEEOriginalChildRationalSeries=rationalSeriesShift electionUEEOriginalRootedRationalSeries := by
  funext n
  cases n with
  | zero=>
    change (electionUEEActualGradedChildNumber 0 : Rat)=0
    rw [election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO]
    rfl
  | succ n=>
    change (electionUEEActualGradedChildNumber (n+1) : Rat)=
      (electionUEEOriginalRootedUnlabeledNumber n : Rat)
    rw [election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA]

theorem election_UEE_ENTIRE_original_BRANCH_series_IS_literal_B_TIMES_ONE_over_ONE_MINUS_B :
    electionUEEOriginalBranchRationalSeries=rationalSeriesProduct electionUEEOriginalChildRationalSeries
      (rationalUnitQuotient (fun n=>rationalSeriesOne n-electionUEEOriginalChildRationalSeries n) rationalSeriesOne) := by
  rw [election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA,
    ←election_UEE_ENTIRE_rooted_one_minus_SHIFT_denominator_IS_literal_ONE_MINUS_xA]
  exact election_UEE_ENTIRE_original_BRANCH_rational_series_IS_genuine_xA_over_ONE_MINUS_xA

/-- Complete rooted clause of the ORIGINAL manuscript: actual B=xA,
actual nonempty SEQ fraction and MSET exp/Adams, unique among ALL rational
series, with the N+1 update schedule valid at EVERY requested order.
Unrooted dissymmetry/CYC and literal evaluator/cache remain separate. -/
theorem election_UEE_ENTIRE_original_ROOTED_displayed_MSET_SEQUENCE_equations_ALL_ORDER_uniqueness_AND_N_PLUS_ONE_update_certificate :
    electionUEEOriginalChildRationalSeries=rationalSeriesShift electionUEEOriginalRootedRationalSeries ∧
    electionUEEOriginalBranchRationalSeries=rationalSeriesProduct electionUEEOriginalChildRationalSeries
      (rationalUnitQuotient (fun n=>rationalSeriesOne n-electionUEEOriginalChildRationalSeries n) rationalSeriesOne) ∧
    electionUEEOriginalRootedRationalSeries=rationalEulerSeries electionUEEOriginalBranchRationalSeries ∧
    (∀ candidate : RationalSeries,candidate=electionUEERootedMsetSequenceOperator candidate→
      candidate=electionUEEOriginalRootedRationalSeries) ∧
    ∀ (bound : Nat) (initial : RationalSeries),RationalSeriesAgreeThrough bound
      (electionUEERootedSeriesIterate initial (bound+1)) electionUEEOriginalRootedRationalSeries :=
  ⟨election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA,
    election_UEE_ENTIRE_original_BRANCH_series_IS_literal_B_TIMES_ONE_over_ONE_MINUS_B,
    election_UEE_ENTIRE_original_ROOTED_graph_count_series_IS_actual_EULER_exp_ADAMS_of_original_BRANCH_series,
    election_UEE_ENTIRE_original_ROOTED_MSET_SEQUENCE_fixed_point_IS_UNIQUE_among_ALL_rational_series,
    election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_updates_recover_ALL_original_coefficients_through_EVERY_N⟩

end


section
open Classical

/-- Direct original graph domain. No block, grammar or counting
condition is included. Nonemptiness is supplied by the physical stock
in the dissymmetry theorem; the unrooted empty coefficient is separate. -/
abbrev ElectionUEEOriginalUnmarkedGraph (V : Type) :=
  {E : V→V→Prop//Loopless E ∧ ElectionOriginalUniqueEntryEdge E}

abbrev ElectionUEEOriginalVertexMarkedGraph (V : Type) := ElectionUEEOriginalUnmarkedGraph V×V

abbrev ElectionUEEOriginalBlockMarkedGraph (V : Type) :=
  Σ graph : ElectionUEEOriginalUnmarkedGraph V,ElectionActualProperSupportBlock graph.val

abbrev ElectionUEEOriginalIncidenceMarkedGraph (V : Type) :=
  {data : ElectionUEEOriginalBlockMarkedGraph V×V//data.fst.snd.val data.snd}

noncomputable def electionUEEOriginalUnmarkedGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionUEEOriginalUnmarkedGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def electionUEEOriginalVertexMarkedGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionUEEOriginalVertexMarkedGraph V) :=
  productListing (electionUEEOriginalUnmarkedGraphListing vertices) vertices

noncomputable def electionUEEOriginalBlockMarkedGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionUEEOriginalBlockMarkedGraph V) :=
  sigmaListing (electionUEEOriginalUnmarkedGraphListing vertices) (fun graph=>electionAVActualProperSupportBlockListing vertices graph.val)

noncomputable def electionUEEOriginalIncidenceMarkedGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionUEEOriginalIncidenceMarkedGraph V) :=
  subtypeListing (productListing (electionUEEOriginalBlockMarkedGraphListing vertices) vertices) _

def electionUEEPhysicalLabelAction {V X : Type} (move : LabelIso V V→X→X)
    (identity : ∀ x,move (LabelIso.identity V) x=x)
    (compose : ∀ g h x,move (h.trans g) x=move g (move h x)) :
    FiniteGroupAction (LabelIso V V) X where
  one:=(labelIsoPointAction V).one
  multiply:=(labelIsoPointAction V).multiply
  inverse:=(labelIsoPointAction V).inverse
  one_multiply:=(labelIsoPointAction V).one_multiply
  multiply_one:=(labelIsoPointAction V).multiply_one
  multiply_assoc:=(labelIsoPointAction V).multiply_assoc
  inverse_multiply:=(labelIsoPointAction V).inverse_multiply
  multiply_inverse:=(labelIsoPointAction V).multiply_inverse
  act:=move
  one_act:=identity
  multiply_act:=compose

def electionUEEOriginalUnmarkedGraphTransport {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (graph : ElectionUEEOriginalUnmarkedGraph V) : ElectionUEEOriginalUnmarkedGraph V :=
  ⟨transportedRelation labels graph.val,(fun v=>graph.property.1 (labels.backward v)),
    election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM vertices vertices
      (transportedRelationIso labels graph.val) graph.property.1 graph.property.2⟩

def electionUEEOriginalUnmarkedGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionUEEOriginalUnmarkedGraph V) :=
  electionUEEPhysicalLabelAction (electionUEEOriginalUnmarkedGraphTransport vertices)
    (fun _=>Subtype.ext rfl) (fun _ _ _=>Subtype.ext rfl)

def electionUEEOriginalVertexMarkedGraphTransport {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (graph : ElectionUEEOriginalVertexMarkedGraph V) : ElectionUEEOriginalVertexMarkedGraph V :=
  (electionUEEOriginalUnmarkedGraphTransport vertices labels graph.fst,labels.forward graph.snd)

def electionUEEOriginalVertexMarkedGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionUEEOriginalVertexMarkedGraph V) :=
  electionUEEPhysicalLabelAction (electionUEEOriginalVertexMarkedGraphTransport vertices)
    (fun _=>Prod.ext (Subtype.ext rfl) rfl) (fun _ _ _=>Prod.ext (Subtype.ext rfl) rfl)

theorem election_UEE_ENTIRE_original_BLOCK_marked_graph_ext {V : Type}
    (first second : ElectionUEEOriginalBlockMarkedGraph V)
    (graphs : first.fst.val=second.fst.val) (blocks : first.snd.val=second.snd.val) : first=second := by
  rcases first with ⟨⟨E,domain⟩,⟨B,block⟩⟩
  rcases second with ⟨⟨F,otherDomain⟩,⟨C,otherBlock⟩⟩
  change E=F at graphs
  change B=C at blocks
  cases graphs
  cases blocks
  rfl

def electionUEEOriginalBlockMarkedGraphTransport {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (graph : ElectionUEEOriginalBlockMarkedGraph V) : ElectionUEEOriginalBlockMarkedGraph V :=
  ⟨electionUEEOriginalUnmarkedGraphTransport vertices labels graph.fst,
    ⟨(fun v=>graph.snd.val (labels.backward v)),
      election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport (transportedRelationIso labels graph.fst.val) graph.snd.property.1,by
        obtain ⟨a,b,first,second,different⟩:=graph.snd.property.2
        exact ⟨labels.forward a,labels.forward b,by simpa only [labels.left_inverse] using first,
          by simpa only [labels.left_inverse] using second,fun same=>different (label_iso_injective labels same)⟩⟩⟩

def electionUEEOriginalBlockMarkedGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionUEEOriginalBlockMarkedGraph V) :=
  electionUEEPhysicalLabelAction (electionUEEOriginalBlockMarkedGraphTransport vertices)
    (fun graph=>election_UEE_ENTIRE_original_BLOCK_marked_graph_ext _ graph rfl rfl)
    (fun _ _ _=>election_UEE_ENTIRE_original_BLOCK_marked_graph_ext _ _ rfl rfl)

def electionUEEOriginalIncidenceMarkedGraphTransport {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (graph : ElectionUEEOriginalIncidenceMarkedGraph V) : ElectionUEEOriginalIncidenceMarkedGraph V :=
  ⟨(electionUEEOriginalBlockMarkedGraphTransport vertices labels graph.val.fst,labels.forward graph.val.snd),by
    change graph.val.fst.snd.val (labels.backward (labels.forward graph.val.snd))
    rw [labels.left_inverse]
    exact graph.property⟩

def electionUEEOriginalIncidenceMarkedGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionUEEOriginalIncidenceMarkedGraph V) :=
  electionUEEPhysicalLabelAction (electionUEEOriginalIncidenceMarkedGraphTransport vertices)
    (fun _=>Subtype.ext (Prod.ext (election_UEE_ENTIRE_original_BLOCK_marked_graph_ext _ _ rfl rfl) rfl))
    (fun _ _ _=>Subtype.ext (Prod.ext (election_UEE_ENTIRE_original_BLOCK_marked_graph_ext _ _ rfl rfl) rfl))

theorem election_UEE_ENTIRE_original_UNMARKED_action_FIXED_IFF_actual_graph_invariant
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (graph : ElectionUEEOriginalUnmarkedGraph V) :
    (electionUEEOriginalUnmarkedGraphAction vertices).act labels graph=graph↔PermutationInvariant labels graph.val := by
  constructor
  · intro same
    exact (election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.val).mpr (congrArg Subtype.val same)
  · intro fixed
    exact Subtype.ext ((election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.val).mp fixed)

theorem election_UEE_ENTIRE_original_VERTEX_marked_action_FIXED_IFF_actual_graph_AND_vertex_fixed
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (graph : ElectionUEEOriginalVertexMarkedGraph V) :
    (electionUEEOriginalVertexMarkedGraphAction vertices).act labels graph=graph↔
      PermutationInvariant labels graph.fst.val ∧ labels.forward graph.snd=graph.snd := by
  constructor
  · intro same
    exact ⟨(election_UEE_ENTIRE_original_UNMARKED_action_FIXED_IFF_actual_graph_invariant vertices labels graph.fst).mp (congrArg Prod.fst same),
      congrArg Prod.snd same⟩
  · intro fixed
    exact Prod.ext ((election_UEE_ENTIRE_original_UNMARKED_action_FIXED_IFF_actual_graph_invariant vertices labels graph.fst).mpr fixed.1) fixed.2

theorem election_UEE_ENTIRE_original_BLOCK_marked_action_FIXED_IFF_actual_graph_AND_block_fixed
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (graph : ElectionUEEOriginalBlockMarkedGraph V) :
    (electionUEEOriginalBlockMarkedGraphAction vertices).act labels graph=graph↔
      PermutationInvariant labels graph.fst.val ∧ ∀ v,graph.snd.val v↔graph.snd.val (labels.forward v) := by
  constructor
  · intro same
    have edges:=congrArg (fun data : ElectionUEEOriginalBlockMarkedGraph V=>data.fst.val) same
    have blocks:=congrArg (fun data : ElectionUEEOriginalBlockMarkedGraph V=>data.snd.val) same
    refine ⟨(election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.fst.val).mpr edges,?_⟩
    intro v
    have atForward:=congrFun blocks (labels.forward v)
    change graph.snd.val (labels.backward (labels.forward v))=graph.snd.val (labels.forward v) at atForward
    rw [labels.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro fixed
    apply election_UEE_ENTIRE_original_BLOCK_marked_graph_ext
    · exact (election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.fst.val).mp fixed.1
    · funext v
      apply propext
      change graph.snd.val (labels.backward v)↔graph.snd.val v
      have atBackward:=fixed.2 (labels.backward v)
      simpa only [labels.right_inverse] using atBackward

theorem election_UEE_ENTIRE_original_INCIDENCE_marked_action_FIXED_IFF_actual_block_graph_AND_vertex_fixed
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (graph : ElectionUEEOriginalIncidenceMarkedGraph V) :
    (electionUEEOriginalIncidenceMarkedGraphAction vertices).act labels graph=graph↔
      (electionUEEOriginalBlockMarkedGraphAction vertices).act labels graph.val.fst=graph.val.fst ∧
        labels.forward graph.val.snd=graph.val.snd := by
  constructor
  · intro same
    have values:=congrArg Subtype.val same
    exact ⟨congrArg Prod.fst values,congrArg Prod.snd values⟩
  · intro fixed
    exact Subtype.ext (Prod.ext fixed.1 fixed.2)

noncomputable def electionUEEOriginalFixedUnmarkedGraphListing {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    FiniteListing {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val} :=
  subtypeListing (electionUEEOriginalUnmarkedGraphListing vertices) _

def electionUEEOriginalFixedUnmarkedGraphLabels {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    LabelIso {graph : ElectionUEEOriginalUnmarkedGraph V//(electionUEEOriginalUnmarkedGraphAction vertices).act labels graph=graph}
      {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val} where
  forward graph:=⟨graph.val,(election_UEE_ENTIRE_original_UNMARKED_action_FIXED_IFF_actual_graph_invariant vertices labels graph.val).mp graph.property⟩
  backward graph:=⟨graph.val,(election_UEE_ENTIRE_original_UNMARKED_action_FIXED_IFF_actual_graph_invariant vertices labels graph.val).mpr graph.property⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

def electionUEEOriginalFixedVertexMarkedGraphLabels {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    LabelIso {graph : ElectionUEEOriginalVertexMarkedGraph V//(electionUEEOriginalVertexMarkedGraphAction vertices).act labels graph=graph}
      (Σ graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val},
        {v : V//labels.forward v=v}) where
  forward graph:=
    let fixed:=(election_UEE_ENTIRE_original_VERTEX_marked_action_FIXED_IFF_actual_graph_AND_vertex_fixed vertices labels graph.val).mp graph.property
    ⟨⟨graph.val.fst,fixed.1⟩,⟨graph.val.snd,fixed.2⟩⟩
  backward graph:=⟨(graph.fst.val,graph.snd.val),
    (election_UEE_ENTIRE_original_VERTEX_marked_action_FIXED_IFF_actual_graph_AND_vertex_fixed vertices labels _).mpr ⟨graph.fst.property,graph.snd.property⟩⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

def electionUEEOriginalFixedBlockMarkedGraphLabels {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    LabelIso {graph : ElectionUEEOriginalBlockMarkedGraph V//(electionUEEOriginalBlockMarkedGraphAction vertices).act labels graph=graph}
      (Σ graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val},
        {B : ElectionActualProperSupportBlock graph.val.val//(electionActualProperSupportBlockPermutation labels graph.property).forward B=B}) where
  forward graph:=
    let fixed:=(election_UEE_ENTIRE_original_BLOCK_marked_action_FIXED_IFF_actual_graph_AND_block_fixed vertices labels graph.val).mp graph.property
    ⟨⟨graph.val.fst,fixed.1⟩,⟨graph.val.snd,
      (election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels fixed.1 graph.val.snd).mpr fixed.2⟩⟩
  backward graph:=⟨⟨graph.fst.val,graph.snd.val⟩,
    (election_UEE_ENTIRE_original_BLOCK_marked_action_FIXED_IFF_actual_graph_AND_block_fixed vertices labels _).mpr
      ⟨graph.fst.property,(election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels graph.fst.property graph.snd.val).mp graph.snd.property⟩⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

def electionUEEOriginalFixedIncidenceMarkedGraphLabels {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    LabelIso {graph : ElectionUEEOriginalIncidenceMarkedGraph V//(electionUEEOriginalIncidenceMarkedGraphAction vertices).act labels graph=graph}
      (Σ graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val},
        ElectionAVActualFixedBlockCutIncidence graph.val.val labels graph.property) where
  forward graph:=
    let fixed:=(election_UEE_ENTIRE_original_INCIDENCE_marked_action_FIXED_IFF_actual_block_graph_AND_vertex_fixed vertices labels graph.val).mp graph.property
    let base:=(election_UEE_ENTIRE_original_BLOCK_marked_action_FIXED_IFF_actual_graph_AND_block_fixed vertices labels graph.val.val.fst).mp fixed.1
    ⟨⟨graph.val.val.fst.fst,base.1⟩,⟨(graph.val.val.snd,graph.val.val.fst.snd),graph.val.property,fixed.2,
      (election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels base.1 graph.val.val.fst.snd).mpr base.2⟩⟩
  backward graph:=⟨⟨(⟨graph.fst.val,graph.snd.val.snd⟩,graph.snd.val.fst),graph.snd.property.1⟩,
    (election_UEE_ENTIRE_original_INCIDENCE_marked_action_FIXED_IFF_actual_block_graph_AND_vertex_fixed vertices labels _).mpr
      ⟨(election_UEE_ENTIRE_original_BLOCK_marked_action_FIXED_IFF_actual_graph_AND_block_fixed vertices labels _).mpr
        ⟨graph.fst.property,(election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels graph.fst.property graph.snd.val.snd).mp graph.snd.property.2.2⟩,
        graph.snd.property.2.1⟩⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

theorem election_UEE_ENTIRE_UNMARKED_action_fixed_count_IS_ENTIRE_original_fixed_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    (groupActionFixedPointListing (electionUEEOriginalUnmarkedGraphAction vertices)
      (electionUEEOriginalUnmarkedGraphListing vertices) labels).elements.length=
      (electionUEEOriginalFixedUnmarkedGraphListing vertices labels).elements.length := by
  let iso:=electionUEEOriginalFixedUnmarkedGraphLabels vertices labels
  exact bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem election_UEE_ENTIRE_VERTEX_action_fixed_count_IS_ENTIRE_original_fixed_GRAPH_TIMES_fixed_VERTEX_count
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    (groupActionFixedPointListing (electionUEEOriginalVertexMarkedGraphAction vertices)
      (electionUEEOriginalVertexMarkedGraphListing vertices) labels).elements.length=
      (electionUEEOriginalFixedUnmarkedGraphListing vertices labels).elements.length*
        (subtypeListing vertices (fun v=>labels.forward v=v)).elements.length := by
  let graphs:=electionUEEOriginalFixedUnmarkedGraphListing vertices labels
  let points:=subtypeListing vertices (fun v=>labels.forward v=v)
  let iso:=electionUEEOriginalFixedVertexMarkedGraphLabels vertices labels
  have moved:=bijection_listing_length
    (groupActionFixedPointListing (electionUEEOriginalVertexMarkedGraphAction vertices)
      (electionUEEOriginalVertexMarkedGraphListing vertices) labels) (sigmaListing graphs (fun _=>points)) iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact moved.trans ((listSigma_length graphs.elements (fun _=>points.elements)).trans (sum_map_constant _ _))

theorem election_UEE_ENTIRE_BLOCK_action_fixed_count_IS_ALL_original_fixed_GRAPH_actual_BLOCK_counts
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    (groupActionFixedPointListing (electionUEEOriginalBlockMarkedGraphAction vertices)
      (electionUEEOriginalBlockMarkedGraphListing vertices) labels).elements.length=
      ((electionUEEOriginalFixedUnmarkedGraphListing vertices labels).elements.map (fun graph=>
        (subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
          (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)).elements.length)).sum := by
  let graphs:=electionUEEOriginalFixedUnmarkedGraphListing vertices labels
  let blocks:=fun graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val}=>
    subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
      (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)
  let iso:=electionUEEOriginalFixedBlockMarkedGraphLabels vertices labels
  have moved:=bijection_listing_length
    (groupActionFixedPointListing (electionUEEOriginalBlockMarkedGraphAction vertices)
      (electionUEEOriginalBlockMarkedGraphListing vertices) labels) (sigmaListing graphs blocks) iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact moved.trans (listSigma_length graphs.elements (fun graph=>(blocks graph).elements))

theorem election_UEE_ENTIRE_INCIDENCE_action_fixed_count_IS_ALL_original_fixed_GRAPH_actual_INCIDENCE_counts
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    (groupActionFixedPointListing (electionUEEOriginalIncidenceMarkedGraphAction vertices)
      (electionUEEOriginalIncidenceMarkedGraphListing vertices) labels).elements.length=
      ((electionUEEOriginalFixedUnmarkedGraphListing vertices labels).elements.map (fun graph=>
        (electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property).elements.length)).sum := by
  let graphs:=electionUEEOriginalFixedUnmarkedGraphListing vertices labels
  let incidences:=fun graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val}=>
    electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property
  let iso:=electionUEEOriginalFixedIncidenceMarkedGraphLabels vertices labels
  have moved:=bijection_listing_length
    (groupActionFixedPointListing (electionUEEOriginalIncidenceMarkedGraphAction vertices)
      (electionUEEOriginalIncidenceMarkedGraphListing vertices) labels) (sigmaListing graphs incidences) iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact moved.trans (listSigma_length graphs.elements (fun graph=>(incidences graph).elements))

/-- The ENTIRE original UEE graph stock, with the actual fixed marks.
The only population premise is a physical vertex, so all original
nonempty graphs are included, including the singleton boundary. -/
theorem election_UEE_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_mark_stocks_satisfy_EXACT_block_tree_DISSYMMETRY
    {V : Type} (vertices : FiniteListing V) (root : V) (labels : LabelIso V V) :
    (groupActionFixedPointListing (electionUEEOriginalUnmarkedGraphAction vertices)
      (electionUEEOriginalUnmarkedGraphListing vertices) labels).elements.length+
    (groupActionFixedPointListing (electionUEEOriginalIncidenceMarkedGraphAction vertices)
      (electionUEEOriginalIncidenceMarkedGraphListing vertices) labels).elements.length=
    (groupActionFixedPointListing (electionUEEOriginalVertexMarkedGraphAction vertices)
      (electionUEEOriginalVertexMarkedGraphListing vertices) labels).elements.length+
    (groupActionFixedPointListing (electionUEEOriginalBlockMarkedGraphAction vertices)
      (electionUEEOriginalBlockMarkedGraphListing vertices) labels).elements.length := by
  rw [election_UEE_ENTIRE_UNMARKED_action_fixed_count_IS_ENTIRE_original_fixed_GRAPH_count,
    election_UEE_ENTIRE_INCIDENCE_action_fixed_count_IS_ALL_original_fixed_GRAPH_actual_INCIDENCE_counts,
    election_UEE_ENTIRE_VERTEX_action_fixed_count_IS_ENTIRE_original_fixed_GRAPH_TIMES_fixed_VERTEX_count,
    election_UEE_ENTIRE_BLOCK_action_fixed_count_IS_ALL_original_fixed_GRAPH_actual_BLOCK_counts]
  have each:∀ graph : {graph : ElectionUEEOriginalUnmarkedGraph V//PermutationInvariant labels graph.val},
      1+(electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property).elements.length=
        (subtypeListing vertices (fun v=>labels.forward v=v)).elements.length+
        (subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
          (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)).elements.length:=by
    intro graph
    exact election_AV_block_dissymmetry_ENTIRE_original_NONEMPTY_strong_GRAPH_fixed_VERTICES_plus_BLOCKS_IS_ONE_plus_INCIDENCES
      vertices root graph.val.property.2.1 labels graph.property
  have totals:=congrArg List.sum (List.map_congr_left
    (l :=(electionUEEOriginalFixedUnmarkedGraphListing vertices labels).elements) (fun graph _=>each graph))
  rw [sum_map_add_weights,sum_map_add_weights,sum_map_constant,sum_map_constant,Nat.mul_one] at totals
  exact totals

noncomputable def electionUEEOriginalUnmarkedOrbitNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionUEEOriginalUnmarkedGraphAction vertices) (electionUEEOriginalUnmarkedGraphListing vertices)).elements.length

noncomputable def electionUEEOriginalVertexMarkedOrbitNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionUEEOriginalVertexMarkedGraphAction vertices) (electionUEEOriginalVertexMarkedGraphListing vertices)).elements.length

noncomputable def electionUEEOriginalBlockMarkedOrbitNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionUEEOriginalBlockMarkedGraphAction vertices) (electionUEEOriginalBlockMarkedGraphListing vertices)).elements.length

noncomputable def electionUEEOriginalIncidenceMarkedOrbitNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionUEEOriginalIncidenceMarkedGraphAction vertices) (electionUEEOriginalIncidenceMarkedGraphListing vertices)).elements.length

/-- Actual unlabeled original graph dissymmetry, at EVERY nonempty
physical population. ALL four mark stocks are genuine original graphs.
No desired CYC, incidence factorization or grammar is assumed. -/
theorem election_UEE_ENTIRE_ALL_original_NONEMPTY_GRAPH_mark_ORBIT_counts_satisfy_EXACT_DISSYMMETRY
    {V : Type} (vertices : FiniteListing V) (root : V) :
    electionUEEOriginalUnmarkedOrbitNumber vertices+electionUEEOriginalIncidenceMarkedOrbitNumber vertices=
      electionUEEOriginalVertexMarkedOrbitNumber vertices+electionUEEOriginalBlockMarkedOrbitNumber vertices := by
  let groups:=labelIsoListing vertices
  have every:=congrArg List.sum (List.map_congr_left (l :=groups.elements) (fun labels _=>
    election_UEE_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_mark_stocks_satisfy_EXACT_block_tree_DISSYMMETRY vertices root labels))
  rw [sum_map_add_weights,sum_map_add_weights,
    finite_group_burnside_sum (electionUEEOriginalUnmarkedGraphAction vertices) groups (electionUEEOriginalUnmarkedGraphListing vertices),
    finite_group_burnside_sum (electionUEEOriginalIncidenceMarkedGraphAction vertices) groups (electionUEEOriginalIncidenceMarkedGraphListing vertices),
    finite_group_burnside_sum (electionUEEOriginalVertexMarkedGraphAction vertices) groups (electionUEEOriginalVertexMarkedGraphListing vertices),
    finite_group_burnside_sum (electionUEEOriginalBlockMarkedGraphAction vertices) groups (electionUEEOriginalBlockMarkedGraphListing vertices)] at every
  change electionUEEOriginalUnmarkedOrbitNumber vertices*groups.elements.length+
      electionUEEOriginalIncidenceMarkedOrbitNumber vertices*groups.elements.length=
    electionUEEOriginalVertexMarkedOrbitNumber vertices*groups.elements.length+
      electionUEEOriginalBlockMarkedOrbitNumber vertices*groups.elements.length at every
  rw [←Nat.add_mul,←Nat.add_mul] at every
  have positive:=finite_group_listing_positive (electionUEEOriginalUnmarkedGraphAction vertices) groups
  exact Nat.eq_of_mul_eq_mul_right positive every

def electionUEEGraphIsoFromWholeTransport {V : Type} (labels : LabelIso V V) {E F : V→V→Prop}
    (same : transportedRelation labels E=F) : GraphIso E F where
  forward:=labels.forward
  backward:=labels.backward
  left_inverse:=labels.left_inverse
  right_inverse:=labels.right_inverse
  edge_iff:=by
    intro a b
    rw [←same]
    exact (transportedRelationIso labels E).edge_iff a b

theorem election_UEE_ENTIRE_actual_GRAPH_ISOMORPHISM_recovers_literal_WHOLE_transported_relation
    {V : Type} {E F : V→V→Prop} (iso : GraphIso E F) :
    transportedRelation ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ E=F := by
  funext a b
  apply propext
  change E (iso.backward a) (iso.backward b)↔F a b
  have same:=iso.edge_iff (iso.backward a) (iso.backward b)
  simpa only [iso.right_inverse] using same

theorem election_UEE_ENTIRE_BLOCK_mark_transport_equality_IFF_WHOLE_GRAPH_and_ALL_physical_MEMBERS
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V)
    (first second : ElectionUEEOriginalBlockMarkedGraph V) :
    (electionUEEOriginalBlockMarkedGraphAction vertices).act labels first=second↔
      transportedRelation labels first.fst.val=second.fst.val ∧
        ∀ v,first.snd.val v↔second.snd.val (labels.forward v) := by
  constructor
  · intro same
    have edges:=congrArg (fun data : ElectionUEEOriginalBlockMarkedGraph V=>data.fst.val) same
    have blocks:=congrArg (fun data : ElectionUEEOriginalBlockMarkedGraph V=>data.snd.val) same
    refine ⟨edges,?_⟩
    intro v
    have atForward:=congrFun blocks (labels.forward v)
    change first.snd.val (labels.backward (labels.forward v))=second.snd.val (labels.forward v) at atForward
    rw [labels.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro same
    apply election_UEE_ENTIRE_original_BLOCK_marked_graph_ext
    · exact same.1
    · funext v
      apply propext
      change first.snd.val (labels.backward v)↔second.snd.val v
      have atBackward:=same.2 (labels.backward v)
      simpa only [labels.right_inverse] using atBackward

theorem election_UEE_ENTIRE_UNMARKED_physical_action_ORBIT_IFF_genuine_WHOLE_GRAPH_ISOMORPHISM
    {V : Type} (vertices : FiniteListing V) (first second : ElectionUEEOriginalUnmarkedGraph V) :
    (groupActionOrbitSetoid (electionUEEOriginalUnmarkedGraphAction vertices)).r first second↔Nonempty (GraphIso first.val second.val) := by
  constructor
  · rintro ⟨labels,same⟩
    exact ⟨electionUEEGraphIsoFromWholeTransport labels (congrArg Subtype.val same)⟩
  · rintro ⟨iso⟩
    refine ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩,Subtype.ext ?_⟩
    exact election_UEE_ENTIRE_actual_GRAPH_ISOMORPHISM_recovers_literal_WHOLE_transported_relation iso

theorem election_UEE_ENTIRE_VERTEX_marked_physical_action_ORBIT_IFF_genuine_ROOT_preserving_GRAPH_ISOMORPHISM
    {V : Type} (vertices : FiniteListing V) (first second : ElectionUEEOriginalVertexMarkedGraph V) :
    (groupActionOrbitSetoid (electionUEEOriginalVertexMarkedGraphAction vertices)).r first second↔
      ∃ iso : GraphIso first.fst.val second.fst.val,iso.forward first.snd=second.snd := by
  constructor
  · rintro ⟨labels,same⟩
    let iso:=electionUEEGraphIsoFromWholeTransport labels
      (congrArg (fun data : ElectionUEEOriginalVertexMarkedGraph V=>data.fst.val) same)
    exact ⟨iso,congrArg Prod.snd same⟩
  · rintro ⟨iso,roots⟩
    refine ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩,Prod.ext (Subtype.ext ?_) roots⟩
    exact election_UEE_ENTIRE_actual_GRAPH_ISOMORPHISM_recovers_literal_WHOLE_transported_relation iso

theorem election_UEE_ENTIRE_BLOCK_marked_physical_action_ORBIT_IFF_genuine_BLOCK_preserving_GRAPH_ISOMORPHISM
    {V : Type} (vertices : FiniteListing V) (first second : ElectionUEEOriginalBlockMarkedGraph V) :
    (groupActionOrbitSetoid (electionUEEOriginalBlockMarkedGraphAction vertices)).r first second↔
      ∃ iso : GraphIso first.fst.val second.fst.val,∀ v,first.snd.val v↔second.snd.val (iso.forward v) := by
  constructor
  · rintro ⟨labels,same⟩
    have physical:=(election_UEE_ENTIRE_BLOCK_mark_transport_equality_IFF_WHOLE_GRAPH_and_ALL_physical_MEMBERS vertices labels first second).mp same
    exact ⟨electionUEEGraphIsoFromWholeTransport labels physical.1,physical.2⟩
  · rintro ⟨iso,members⟩
    refine ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩,?_⟩
    apply (election_UEE_ENTIRE_BLOCK_mark_transport_equality_IFF_WHOLE_GRAPH_and_ALL_physical_MEMBERS vertices _ first second).mpr
    exact ⟨election_UEE_ENTIRE_actual_GRAPH_ISOMORPHISM_recovers_literal_WHOLE_transported_relation iso,members⟩

theorem election_UEE_ENTIRE_INCIDENCE_marked_physical_action_ORBIT_IFF_genuine_VERTEX_BLOCK_preserving_GRAPH_ISOMORPHISM
    {V : Type} (vertices : FiniteListing V) (first second : ElectionUEEOriginalIncidenceMarkedGraph V) :
    (groupActionOrbitSetoid (electionUEEOriginalIncidenceMarkedGraphAction vertices)).r first second↔
      ∃ iso : GraphIso first.val.fst.fst.val second.val.fst.fst.val,
        iso.forward first.val.snd=second.val.snd ∧ ∀ v,first.val.fst.snd.val v↔second.val.fst.snd.val (iso.forward v) := by
  constructor
  · rintro ⟨labels,same⟩
    have values:=congrArg Subtype.val same
    have blocks:=congrArg Prod.fst values
    have physical:=(election_UEE_ENTIRE_BLOCK_mark_transport_equality_IFF_WHOLE_GRAPH_and_ALL_physical_MEMBERS vertices labels first.val.fst second.val.fst).mp blocks
    exact ⟨electionUEEGraphIsoFromWholeTransport labels physical.1,congrArg Prod.snd values,physical.2⟩
  · rintro ⟨iso,roots,members⟩
    let labels:LabelIso V V:=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    have blocks:(electionUEEOriginalBlockMarkedGraphAction vertices).act labels first.val.fst=second.val.fst:=
      (election_UEE_ENTIRE_BLOCK_mark_transport_equality_IFF_WHOLE_GRAPH_and_ALL_physical_MEMBERS vertices labels first.val.fst second.val.fst).mpr
        ⟨election_UEE_ENTIRE_actual_GRAPH_ISOMORPHISM_recovers_literal_WHOLE_transported_relation iso,members⟩
    exact ⟨labels,Subtype.ext (Prod.ext blocks roots)⟩

def electionUEEPhysicalSetoid {X : Type} (orbits : Setoid X) (physical : X→X→Prop)
    (same : ∀ a b,orbits.r a b↔physical a b) : Setoid X where
  r:=physical
  iseqv:=⟨fun a=>(same a a).mp (orbits.iseqv.refl a),
    fun {a b} related=>(same b a).mp (orbits.iseqv.symm ((same a b).mpr related)),
    fun {a b c} first second=>(same a c).mp (orbits.iseqv.trans ((same a b).mpr first) ((same b c).mpr second))⟩

def electionUEEOriginalUnmarkedGraphIsomorphismSetoid {V : Type} (vertices : FiniteListing V) :
    Setoid (ElectionUEEOriginalUnmarkedGraph V) :=
  electionUEEPhysicalSetoid (groupActionOrbitSetoid (electionUEEOriginalUnmarkedGraphAction vertices))
    (fun first second=>Nonempty (GraphIso first.val second.val))
    (election_UEE_ENTIRE_UNMARKED_physical_action_ORBIT_IFF_genuine_WHOLE_GRAPH_ISOMORPHISM vertices)

def electionUEEOriginalVertexMarkedGraphIsomorphismSetoid {V : Type} (vertices : FiniteListing V) :
    Setoid (ElectionUEEOriginalVertexMarkedGraph V) :=
  electionUEEPhysicalSetoid (groupActionOrbitSetoid (electionUEEOriginalVertexMarkedGraphAction vertices))
    (fun first second=>∃ iso : GraphIso first.fst.val second.fst.val,iso.forward first.snd=second.snd)
    (election_UEE_ENTIRE_VERTEX_marked_physical_action_ORBIT_IFF_genuine_ROOT_preserving_GRAPH_ISOMORPHISM vertices)

def electionUEEOriginalBlockMarkedGraphIsomorphismSetoid {V : Type} (vertices : FiniteListing V) :
    Setoid (ElectionUEEOriginalBlockMarkedGraph V) :=
  electionUEEPhysicalSetoid (groupActionOrbitSetoid (electionUEEOriginalBlockMarkedGraphAction vertices))
    (fun first second=>∃ iso : GraphIso first.fst.val second.fst.val,∀ v,first.snd.val v↔second.snd.val (iso.forward v))
    (election_UEE_ENTIRE_BLOCK_marked_physical_action_ORBIT_IFF_genuine_BLOCK_preserving_GRAPH_ISOMORPHISM vertices)

def electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid {V : Type} (vertices : FiniteListing V) :
    Setoid (ElectionUEEOriginalIncidenceMarkedGraph V) :=
  electionUEEPhysicalSetoid (groupActionOrbitSetoid (electionUEEOriginalIncidenceMarkedGraphAction vertices))
    (fun first second=>∃ iso : GraphIso first.val.fst.fst.val second.val.fst.fst.val,
      iso.forward first.val.snd=second.val.snd ∧ ∀ v,first.val.fst.snd.val v↔second.val.fst.snd.val (iso.forward v))
    (election_UEE_ENTIRE_INCIDENCE_marked_physical_action_ORBIT_IFF_genuine_VERTEX_BLOCK_preserving_GRAPH_ISOMORPHISM vertices)

def electionUEEPhysicalQuotientLabels {X : Type} (first second : Setoid X)
    (same : ∀ a b,first.r a b↔second.r a b) : LabelIso (Quotient first) (Quotient second) where
  forward:=Quotient.lift (fun graph=>Quotient.mk second graph) (fun a b related=>Quotient.sound ((same a b).mp related))
  backward:=Quotient.lift (fun graph=>Quotient.mk first graph) (fun a b related=>Quotient.sound ((same a b).mpr related))
  left_inverse:=by intro graph;induction graph using Quotient.inductionOn with | h graph=>rfl
  right_inverse:=by intro graph;induction graph using Quotient.inductionOn with | h graph=>rfl

/-- BOTH actual graph-isomorphism-class/action-orbit maps are identity
on the entire original physical graph and EVERY actual marked member. -/
def electionUEEOriginalUnmarkedClassOrbitLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalUnmarkedGraphIsomorphismSetoid vertices))
      (GroupActionOrbit (electionUEEOriginalUnmarkedGraphAction vertices)) :=
  electionUEEPhysicalQuotientLabels _ _ (fun a b=>
    (election_UEE_ENTIRE_UNMARKED_physical_action_ORBIT_IFF_genuine_WHOLE_GRAPH_ISOMORPHISM vertices a b).symm)

def electionUEEOriginalVertexMarkedClassOrbitLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices))
      (GroupActionOrbit (electionUEEOriginalVertexMarkedGraphAction vertices)) :=
  electionUEEPhysicalQuotientLabels _ _ (fun a b=>
    (election_UEE_ENTIRE_VERTEX_marked_physical_action_ORBIT_IFF_genuine_ROOT_preserving_GRAPH_ISOMORPHISM vertices a b).symm)

def electionUEEOriginalBlockMarkedClassOrbitLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices))
      (GroupActionOrbit (electionUEEOriginalBlockMarkedGraphAction vertices)) :=
  electionUEEPhysicalQuotientLabels _ _ (fun a b=>
    (election_UEE_ENTIRE_BLOCK_marked_physical_action_ORBIT_IFF_genuine_BLOCK_preserving_GRAPH_ISOMORPHISM vertices a b).symm)

def electionUEEOriginalIncidenceMarkedClassOrbitLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices))
      (GroupActionOrbit (electionUEEOriginalIncidenceMarkedGraphAction vertices)) :=
  electionUEEPhysicalQuotientLabels _ _ (fun a b=>
    (election_UEE_ENTIRE_INCIDENCE_marked_physical_action_ORBIT_IFF_genuine_VERTEX_BLOCK_preserving_GRAPH_ISOMORPHISM vertices a b).symm)

noncomputable def electionUEEOriginalUnmarkedClassNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalUnmarkedGraphListing vertices) (electionUEEOriginalUnmarkedGraphIsomorphismSetoid vertices)⟩

noncomputable def electionUEEOriginalVertexMarkedClassNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalVertexMarkedGraphListing vertices) (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices)⟩

noncomputable def electionUEEOriginalBlockMarkedClassNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalBlockMarkedGraphListing vertices) (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices)⟩

noncomputable def electionUEEOriginalIncidenceMarkedClassNumber {V : Type} (vertices : FiniteListing V) : Nat :=
  finiteCardinality ⟨quotientListing (electionUEEOriginalIncidenceMarkedGraphListing vertices) (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices)⟩

theorem election_UEE_ENTIRE_original_UNMARKED_CLASS_count_IS_actual_physical_ORBIT_count
    {V : Type} (vertices : FiniteListing V) : electionUEEOriginalUnmarkedClassNumber vertices=electionUEEOriginalUnmarkedOrbitNumber vertices := by
  let labels:=electionUEEOriginalUnmarkedClassOrbitLabels vertices
  exact (cardinality_bijection _ ⟨groupActionOrbitListing (electionUEEOriginalUnmarkedGraphAction vertices) (electionUEEOriginalUnmarkedGraphListing vertices)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_from_listing _ _)

theorem election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_count_IS_actual_physical_ORBIT_count
    {V : Type} (vertices : FiniteListing V) : electionUEEOriginalVertexMarkedClassNumber vertices=electionUEEOriginalVertexMarkedOrbitNumber vertices := by
  let labels:=electionUEEOriginalVertexMarkedClassOrbitLabels vertices
  exact (cardinality_bijection _ ⟨groupActionOrbitListing (electionUEEOriginalVertexMarkedGraphAction vertices) (electionUEEOriginalVertexMarkedGraphListing vertices)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_from_listing _ _)

theorem election_UEE_ENTIRE_original_BLOCK_MARKED_CLASS_count_IS_actual_physical_ORBIT_count
    {V : Type} (vertices : FiniteListing V) : electionUEEOriginalBlockMarkedClassNumber vertices=electionUEEOriginalBlockMarkedOrbitNumber vertices := by
  let labels:=electionUEEOriginalBlockMarkedClassOrbitLabels vertices
  exact (cardinality_bijection _ ⟨groupActionOrbitListing (electionUEEOriginalBlockMarkedGraphAction vertices) (electionUEEOriginalBlockMarkedGraphListing vertices)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_from_listing _ _)

theorem election_UEE_ENTIRE_original_INCIDENCE_MARKED_CLASS_count_IS_actual_physical_ORBIT_count
    {V : Type} (vertices : FiniteListing V) : electionUEEOriginalIncidenceMarkedClassNumber vertices=electionUEEOriginalIncidenceMarkedOrbitNumber vertices := by
  let labels:=electionUEEOriginalIncidenceMarkedClassOrbitLabels vertices
  exact (cardinality_bijection _ ⟨groupActionOrbitListing (electionUEEOriginalIncidenceMarkedGraphAction vertices) (electionUEEOriginalIncidenceMarkedGraphListing vertices)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_from_listing _ _)

/-- WHOLE original unrooted graph CLASS dissymmetry, including every
actual arc, vertex, maximal proper block and incidence. Every quotient
uses literal whole-graph isomorphisms preserving its actual mark. -/
theorem election_UEE_ENTIRE_ALL_original_NONEMPTY_GRAPH_ISOMORPHISM_CLASS_counts_satisfy_exact_DISSYMMETRY
    {V : Type} (vertices : FiniteListing V) (root : V) :
    electionUEEOriginalUnmarkedClassNumber vertices+electionUEEOriginalIncidenceMarkedClassNumber vertices=
      electionUEEOriginalVertexMarkedClassNumber vertices+electionUEEOriginalBlockMarkedClassNumber vertices := by
  rw [election_UEE_ENTIRE_original_UNMARKED_CLASS_count_IS_actual_physical_ORBIT_count,
    election_UEE_ENTIRE_original_INCIDENCE_MARKED_CLASS_count_IS_actual_physical_ORBIT_count,
    election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_count_IS_actual_physical_ORBIT_count,
    election_UEE_ENTIRE_original_BLOCK_MARKED_CLASS_count_IS_actual_physical_ORBIT_count]
  exact election_UEE_ENTIRE_ALL_original_NONEMPTY_GRAPH_mark_ORBIT_counts_satisfy_EXACT_DISSYMMETRY vertices root

def electionUEEOriginalVertexMarkedRootedData {V : Type} (vertices : FiniteListing V)
    (graph : ElectionUEEOriginalVertexMarkedGraph V) : ElectionUEEFiniteRootedGraph where
  carrier:=V
  vertices:=vertices
  root:=graph.snd
  graph:=graph.fst.val
  loopless:=graph.fst.property.1
  uee:=graph.fst.property.2

noncomputable def electionUEEOriginalVertexMarkedChildCode {V : Type} (vertices : FiniteListing V) :
    Quotient (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices)→
      {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=vertices.elements.length} :=
  Quotient.lift (fun graph=>⟨Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid
    (electionUEEOriginalVertexMarkedRootedData vertices graph),rfl⟩) (by
      intro first second related
      apply Subtype.ext
      exact Quotient.sound related)

theorem election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_INJECTIVE
    {V : Type} (vertices : FiniteListing V)
    (first second : Quotient (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices))
    (same : electionUEEOriginalVertexMarkedChildCode vertices first=electionUEEOriginalVertexMarkedChildCode vertices second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      have related:electionUEEFiniteRootedGraphIsomorphismSetoid.r
          (electionUEEOriginalVertexMarkedRootedData vertices first) (electionUEEOriginalVertexMarkedRootedData vertices second):=
        Quotient.exact (congrArg Subtype.val same)
      exact related

/-- EVERY actual rooted child class of the given full population has
an original vertex-marked graph representative on THIS physical stock. -/
theorem election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_SURJECTIVE
    {V : Type} (vertices : FiniteListing V)
    (atom : {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=vertices.elements.length}) :
    ∃ graph : Quotient (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices),
      electionUEEOriginalVertexMarkedChildCode vertices graph=atom := by
  rcases atom with ⟨atom,weight⟩
  induction atom using Quotient.inductionOn with
  | h data=>
    change data.vertices.elements.length=vertices.elements.length at weight
    let labels:=equalSizeLabelIso data.vertices vertices weight
    let graph:ElectionUEEOriginalUnmarkedGraph V:=⟨transportedRelation labels data.graph,
      (fun v=>data.loopless (labels.backward v)),
      election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM data.vertices vertices
        (transportedRelationIso labels data.graph) data.loopless data.uee⟩
    let marked:ElectionUEEOriginalVertexMarkedGraph V:=(graph,labels.forward data.root)
    refine ⟨Quotient.mk _ marked,Subtype.ext (Quotient.sound ?_)⟩
    let iso:GraphIso (electionUEEOriginalVertexMarkedRootedData vertices marked).graph data.graph:=
      (transportedRelationIso labels data.graph).symm
    exact ⟨iso,labels.left_inverse data.root⟩

noncomputable def electionUEEOriginalVertexMarkedChildLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalVertexMarkedGraphIsomorphismSetoid vertices))
      {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=vertices.elements.length} where
  forward:=electionUEEOriginalVertexMarkedChildCode vertices
  backward atom:=Classical.choose (election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_SURJECTIVE vertices atom)
  left_inverse graph:=election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_INJECTIVE vertices _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_SURJECTIVE vertices
      (electionUEEOriginalVertexMarkedChildCode vertices graph)))
  right_inverse atom:=Classical.choose_spec (election_UEE_ENTIRE_original_VERTEX_MARKED_CLASS_to_actual_B_CLASS_code_IS_SURJECTIVE vertices atom)

theorem election_UEE_ENTIRE_original_VERTEX_MARKED_GRAPH_CLASS_count_IS_genuine_original_B_coefficient
    {V : Type} (vertices : FiniteListing V) :
    electionUEEOriginalVertexMarkedClassNumber vertices=electionUEEActualGradedChildNumber vertices.elements.length := by
  let labels:=electionUEEOriginalVertexMarkedChildLabels vertices
  exact cardinality_bijection _ ⟨electionUEEGradedChildClassListing vertices.elements.length⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_original_VERTEX_MARKED_GRAPH_CLASS_count_on_SIZE_n_PLUS_ONE_IS_original_A_n
    (n : Nat) : electionUEEOriginalVertexMarkedClassNumber (finListing (n+1))=electionUEEOriginalRootedUnlabeledNumber n := by
  rw [election_UEE_ENTIRE_original_VERTEX_MARKED_GRAPH_CLASS_count_IS_genuine_original_B_coefficient,fin_listing_length,
    election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA]

/-- Exact all-positive-population original unrooted CLASS count,
joined to the genuine already-proved rooted coefficient. Proper-block
and incidence class factors still require their CYC/SEQ count bridges. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_UNROOTED_GRAPH_CLASS_plus_INCIDENCE_IS_original_ROOTED_A_plus_PROPER_BLOCK_CLASS
    (n : Nat) :
    electionUEEOriginalUnmarkedClassNumber (finListing (n+1))+
      electionUEEOriginalIncidenceMarkedClassNumber (finListing (n+1))=
    electionUEEOriginalRootedUnlabeledNumber n+electionUEEOriginalBlockMarkedClassNumber (finListing (n+1)) := by
  have actual:=election_UEE_ENTIRE_ALL_original_NONEMPTY_GRAPH_ISOMORPHISM_CLASS_counts_satisfy_exact_DISSYMMETRY
    (finListing (n+1)) (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1))
  rw [election_UEE_ENTIRE_original_VERTEX_MARKED_GRAPH_CLASS_count_on_SIZE_n_PLUS_ONE_IS_original_A_n] at actual
  exact actual

end


section
open Classical

theorem election_UEE_ENTIRE_BRANCH_family_equal_bags_AND_selected_words_supply_selected_SLOT_preserving_bijection
    (first second : ElectionUEEFiniteBranchWordFamily) (chosen : first.slots) (target : second.slots)
    (bags : Quotient.mk electionUEEBranchWordFamilySetoid first=Quotient.mk electionUEEBranchWordFamilySetoid second)
    (selected : first.words chosen=second.words target) :
    ∃ labels : LabelIso first.slots second.slots,(∀ i,first.words i=second.words (labels.forward i)) ∧ labels.forward chosen=target := by
  obtain ⟨original,words⟩:=Quotient.exact bags
  have equivalent:second.words (original.forward chosen)=second.words target:=(words chosen).symm.trans selected
  let exchange:=swapLabelIso (original.forward chosen) target
  have unchanged:∀ i,second.words (exchange.forward i)=second.words i:=by
    intro i
    change second.words (swapLabels (original.forward chosen) target i)=second.words i
    by_cases firstPosition:i=original.forward chosen
    · subst i
      rw [swap_labels_first]
      exact equivalent.symm
    · by_cases lastPosition:i=target
      · subst i
        simp only [swapLabels,firstPosition,ite_false,ite_true]
        exact equivalent
      · simp only [swapLabels,firstPosition,lastPosition,ite_false]
  exact ⟨original.trans exchange,fun i=>(words i).trans (unchanged (original.forward i)).symm,
    swap_labels_first (original.forward chosen) target⟩

noncomputable def electionUEEPointedSetBranchIsomorphisms
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (words : ∀ C,(electionUEERootedSetBranchWordFamily vertices first).words C=
      (electionUEERootedSetBranchWordFamily targets second).words (blocks.forward C)) :
    ElectionUEESetBranchIsomorphisms vertices targets first second blocks := by
  have graphs:∀ C,∃ iso : GraphIso (electionUEERootedSetCompiledBranch vertices first C).val
      (electionUEERootedSetCompiledBranch targets second (blocks.forward C)).val,
      iso.forward (electionAVRootPartitionCellRoot first.fst C)=electionAVRootPartitionCellRoot second.fst (blocks.forward C):=by
    intro C
    exact (election_UEE_ENTIRE_original_BRANCH_GRAPH_isomorphism_IFF_equal_independent_weighted_CHILD_CLASS_words
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst C))
      (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst (blocks.forward C)))
      _ _ (first.snd C) (second.snd (blocks.forward C))).mpr (congrArg Subtype.val (words C))
  exact {graphs:=fun C=>Classical.choose (graphs C),roots:=fun C=>Classical.choose_spec (graphs C)}

noncomputable def electionUEEPointedSetGluedGraphIso
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (children : ElectionUEESetBranchIsomorphisms vertices targets first second blocks)
    (physical : ElectionUEESetPhysicalGluing first second blocks children) :
    GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val := by
  let labels:=electionUEERootedPrivateLabels physical.labels
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  constructor
  · intro edge
    obtain ⟨C,ha,hb,localEdge⟩:=(election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first a b).mp edge
    have actual:((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((children.graphs C).forward ⟨a,ha⟩).val ((children.graphs C).forward ⟨b,hb⟩).val:=
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION targets second _ _).mpr
        ⟨blocks.forward C,((children.graphs C).forward ⟨a,ha⟩).property,((children.graphs C).forward ⟨b,hb⟩).property,
          ((children.graphs C).edge_iff ⟨a,ha⟩ ⟨b,hb⟩).mp localEdge⟩
    change ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
      ((electionUEERootedPrivateLabels physical.labels).forward a) ((electionUEERootedPrivateLabels physical.labels).forward b)
    rw [physical.cells C ⟨a,ha⟩,physical.cells C ⟨b,hb⟩]
    exact actual
  · intro edge
    obtain ⟨D,ha,hb,localEdge⟩:=(election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION targets second _ _).mp edge
    obtain ⟨C,rfl⟩ : ∃ C,blocks.forward C=D:=⟨blocks.backward D,blocks.right_inverse D⟩
    let x : {v : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) v}:=⟨labels.forward a,ha⟩
    let y : {v : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) v}:=⟨labels.forward b,hb⟩
    have old:((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
        ((children.graphs C).backward x).val ((children.graphs C).backward y).val:=
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first _ _).mpr
        ⟨C,((children.graphs C).backward x).property,((children.graphs C).backward y).property,
          ((children.graphs C).symm.edge_iff x y).mp localEdge⟩
    have firstValue:((children.graphs C).backward x).val=a:=label_iso_injective labels
      ((physical.cells C ((children.graphs C).backward x)).trans (congrArg Subtype.val ((children.graphs C).right_inverse x)))
    have secondValue:((children.graphs C).backward y).val=b:=label_iso_injective labels
      ((physical.cells C ((children.graphs C).backward y)).trans (congrArg Subtype.val ((children.graphs C).right_inverse y)))
    simpa only [firstValue,secondValue] using old

theorem election_UEE_ENTIRE_selected_SET_glued_graph_map_preserves_EVERY_original_COMPONENT_cell
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (blocks : LabelIso (Quotient first.fst) (Quotient second.fst))
    (children : ElectionUEESetBranchIsomorphisms vertices targets first second blocks)
    (physical : ElectionUEESetPhysicalGluing first second blocks children)
    (C : Quotient first.fst) (v : Sum Unit U) :
    electionAVRootPartitionCell first.fst C v↔electionAVRootPartitionCell second.fst (blocks.forward C)
      ((electionUEEPointedSetGluedGraphIso vertices targets first second blocks children physical).forward v) := by
  let labels:=electionUEERootedPrivateLabels physical.labels
  constructor
  · intro member
    have moved:=physical.cells C ⟨v,member⟩
    have target:=((children.graphs C).forward ⟨v,member⟩).property
    change electionAVRootPartitionCell second.fst (blocks.forward C) (labels.forward v)
    rw [moved]
    exact target
  · intro member
    let target : {w : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) w}:=⟨labels.forward v,member⟩
    let original:=(children.graphs C).backward target
    have same:labels.forward original.val=labels.forward v:=
      (physical.cells C original).trans (congrArg Subtype.val ((children.graphs C).right_inverse target))
    have values:=label_iso_injective labels same
    exact values ▸ original.property

abbrev ElectionUEEPointedSetSource {U : Type} (vertices : FiniteListing U) :=
  Σ source : ElectionUEEOriginalRootedSetSequenceSource vertices,Quotient source.fst

noncomputable def electionUEEPointedSetSourceBag {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEPointedSetSource vertices) : ElectionUEEBranchClassMultiset :=
  Quotient.mk electionUEEBranchWordFamilySetoid (electionUEERootedSetBranchWordFamily vertices source.fst)

noncomputable def electionUEEPointedSetSourceWord {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEPointedSetSource vertices) : ElectionUEEBranchClassWord :=
  (electionUEERootedSetBranchWordFamily vertices source.fst).words source.snd

def ElectionUEEPointedSetSourceIsomorphic {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEPointedSetSource vertices) (second : ElectionUEEPointedSetSource targets) : Prop :=
  ∃ iso : GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first.fst).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second.fst).val,
    iso.forward (Sum.inl ())=Sum.inl () ∧ ∀ v,electionAVRootPartitionCell first.fst.fst first.snd v↔
      electionAVRootPartitionCell second.fst.fst second.snd (iso.forward v)

/-- The selected actual branch is retained through the COMPLETE
original graph map. Equal words in repeated branches are aligned by a
literal finite index exchange, preserving EVERY other word occurrence. -/
theorem election_UEE_ENTIRE_pointed_SET_equal_genuine_BAG_AND_selected_WORD_supply_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEPointedSetSource vertices) (second : ElectionUEEPointedSetSource targets)
    (bags : electionUEEPointedSetSourceBag vertices first=electionUEEPointedSetSourceBag targets second)
    (words : electionUEEPointedSetSourceWord vertices first=electionUEEPointedSetSourceWord targets second) :
    ElectionUEEPointedSetSourceIsomorphic vertices targets first second := by
  obtain ⟨blocks,allWords,selected⟩:=
    election_UEE_ENTIRE_BRANCH_family_equal_bags_AND_selected_words_supply_selected_SLOT_preserving_bijection
      (electionUEERootedSetBranchWordFamily vertices first.fst) (electionUEERootedSetBranchWordFamily targets second.fst)
      first.snd second.snd bags words
  let children:=electionUEEPointedSetBranchIsomorphisms vertices targets first.fst second.fst blocks allWords
  let physical:=electionUEESetGluePhysicalLabels vertices targets first.fst second.fst blocks children
  let iso:=electionUEEPointedSetGluedGraphIso vertices targets first.fst second.fst blocks children physical
  refine ⟨iso,rfl,?_⟩
  intro v
  have moved:=election_UEE_ENTIRE_selected_SET_glued_graph_map_preserves_EVERY_original_COMPONENT_cell
    vertices targets first.fst second.fst blocks children physical first.snd v
  rw [selected] at moved
  exact moved

theorem election_UEE_ENTIRE_pointed_SET_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM_recovers_genuine_BAG_AND_selected_WORD
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEPointedSetSource vertices) (second : ElectionUEEPointedSetSource targets)
    (isomorphic : ElectionUEEPointedSetSourceIsomorphic vertices targets first second) :
    electionUEEPointedSetSourceBag vertices first=electionUEEPointedSetSourceBag targets second ∧
      electionUEEPointedSetSourceWord vertices first=electionUEEPointedSetSourceWord targets second := by
  obtain ⟨iso,atRoot,cells⟩:=isomorphic
  have bags:=(election_UEE_ENTIRE_original_ROOTED_GRAPH_isomorphism_IFF_independent_BRANCH_MULTISET_equality
    vertices targets first.fst second.fst).mp ⟨iso,atRoot⟩
  let labels:=electionUEERootedIsoPrivateLabels iso atRoot
  have edges:∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first.fst).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second.fst).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b):=by
    intro a b
    simpa only [labels,election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX] using iso.edge_iff a b
  have compatible:=election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_DERIVES_ALL_independent_SET_SEQUENCE_data
    vertices targets first.fst second.fst labels edges
  let blocks:=electionUEERootPartitionBlockLabels first.fst.fst second.fst.fst labels compatible.partition
  have selected:blocks.forward first.snd=second.snd:=by
    obtain ⟨u,present⟩:=Quotient.exists_rep first.snd
    have member:electionAVRootPartitionCell first.fst.fst first.snd (Sum.inr u):=present
    have target:=(cells (Sum.inr u)).mp member
    have coord:iso.forward (Sum.inr u)=(electionUEERootedPrivateLabels labels).forward (Sum.inr u):=
      (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX iso atRoot (Sum.inr u)).symm
    rw [coord] at target
    change Quotient.mk second.fst.fst (labels.forward u)=second.snd at target
    rw [←present]
    exact target
  have allWords:∀ C,(electionUEERootedSetBranchWordFamily vertices first.fst).words C=
      (electionUEERootedSetBranchWordFamily targets second.fst).words (blocks.forward C):=by
    intro C
    apply Subtype.ext
    exact election_UEE_ENTIRE_independent_SEQUENCE_isomorphism_preserves_ENTIRE_weighted_CHILD_CLASS_word
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst.fst C))
      (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst.fst (blocks.forward C)))
      _ _ _ _ _ (compatible.children C)
  refine ⟨bags,?_⟩
  have word:=allWords first.snd
  rw [selected] at word
  exact word

theorem election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEPointedSetSource vertices) (second : ElectionUEEPointedSetSource targets) :
    ElectionUEEPointedSetSourceIsomorphic vertices targets first second↔
      electionUEEPointedSetSourceBag vertices first=electionUEEPointedSetSourceBag targets second ∧
      electionUEEPointedSetSourceWord vertices first=electionUEEPointedSetSourceWord targets second :=
  ⟨election_UEE_ENTIRE_pointed_SET_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM_recovers_genuine_BAG_AND_selected_WORD vertices targets first second,
    fun ⟨bags,words⟩=>election_UEE_ENTIRE_pointed_SET_equal_genuine_BAG_AND_selected_WORD_supply_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM
      vertices targets first second bags words⟩

theorem election_UEE_ENTIRE_EVERY_selected_BRANCH_family_WORD_has_POSITIVE_actual_multiplicity
    (family : ElectionUEEFiniteBranchWordFamily) (selected : family.slots) :
    0<electionUEEBranchFamilyMultiplicity family (family.words selected) := by
  let listing:=tagFiberListing family.indices family.words (family.words selected)
  have member:=listing.complete ⟨selected,rfl⟩
  change 0<listing.elements.length
  cases same:listing.elements with
  | nil=>rw [same] at member;cases member
  | cons first rest=>simp only [same,List.length_cons];omega

theorem election_UEE_ENTIRE_POSITIVE_actual_BRANCH_family_multiplicity_supplies_genuine_selected_SLOT
    (family : ElectionUEEFiniteBranchWordFamily) (word : ElectionUEEBranchClassWord)
    (positive : 0<electionUEEBranchFamilyMultiplicity family word) : ∃ selected,family.words selected=word := by
  let listing:=tagFiberListing family.indices family.words word
  change 0<listing.elements.length at positive
  cases same:listing.elements with
  | nil=>rw [same] at positive;cases positive
  | cons selected rest=>exact ⟨selected.val,selected.property⟩

def electionUEEPointedSetSourceIsomorphismSetoid {U : Type} (vertices : FiniteListing U) :
    Setoid (ElectionUEEPointedSetSource vertices) where
  r:=ElectionUEEPointedSetSourceIsomorphic vertices vertices
  iseqv:=⟨fun first=>(election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices first first).mpr ⟨rfl,rfl⟩,
    (by
      intro first second related
      have same:=(election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices first second).mp related
      exact (election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices second first).mpr ⟨same.1.symm,same.2.symm⟩),
    (by
      intro first second third left right
      have a:=(election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices first second).mp left
      have b:=(election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices second third).mp right
      exact (election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality vertices vertices first third).mpr
        ⟨a.1.trans b.1,a.2.trans b.2⟩)⟩

theorem election_UEE_ENTIRE_pointed_SET_genuine_BAG_weight_IS_ENTIRE_original_PRIVATE_population
    (n : Nat) (source : ElectionUEEPointedSetSource (finListing n)) :
    electionUEEBranchClassMultisetWeight (electionUEEPointedSetSourceBag (finListing n) source)=n :=
  (election_UEE_ENTIRE_independent_ROOTED_SET_branch_MULTISET_weight_IS_ENTIRE_original_PRIVATE_population (finListing n) source.fst).trans
    (fin_listing_length n)

abbrev ElectionUEEPointedMultiplicityStock (n : Nat) :=
  Σ word : ElectionUEEBoundedBranchClassWords n,
    {counts : ElectionUEEBranchCappedMultiplicityVectors n n//1≤counts.val word}

theorem election_UEE_ENTIRE_pointed_multiplicity_stock_ext
    (n : Nat) (first second : ElectionUEEPointedMultiplicityStock n)
    (words : first.fst=second.fst) (counts : first.snd.val=second.snd.val) : first=second := by
  rcases first with ⟨word,vector,positive⟩
  rcases second with ⟨target,other,available⟩
  cases words
  cases counts
  rfl

noncomputable def electionUEEPointedSetMultiplicityCode (n : Nat)
    (source : ElectionUEEPointedSetSource (finListing n)) : ElectionUEEPointedMultiplicityStock n :=
  let family:=electionUEERootedSetBranchWordFamily (finListing n) source.fst
  let word:ElectionUEEBoundedBranchClassWords n:=⟨family.words source.snd,
    Nat.le_trans (election_UEE_ENTIRE_BRANCH_family_EVERY_slot_weight_IS_bounded_BY_ENTIRE_mass family source.snd)
      (Nat.le_of_eq (election_UEE_ENTIRE_pointed_SET_genuine_BAG_weight_IS_ENTIRE_original_PRIVATE_population n source))⟩
  let bag:{bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}:=
    ⟨electionUEEPointedSetSourceBag (finListing n) source,
      election_UEE_ENTIRE_pointed_SET_genuine_BAG_weight_IS_ENTIRE_original_PRIVATE_population n source⟩
  ⟨word,⟨electionUEEMultisetCappedMultiplicityCode n n (Nat.le_refl n) bag,by
    change 1≤electionUEEBranchFamilyMultiplicity family (family.words source.snd)
    have positive:=election_UEE_ENTIRE_EVERY_selected_BRANCH_family_WORD_has_POSITIVE_actual_multiplicity family source.snd
    omega⟩⟩

theorem election_UEE_ENTIRE_pointed_SET_multiplicity_code_preserved_BY_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM
    (n : Nat) (first second : ElectionUEEPointedSetSource (finListing n))
    (related : ElectionUEEPointedSetSourceIsomorphic (finListing n) (finListing n) first second) :
    electionUEEPointedSetMultiplicityCode n first=electionUEEPointedSetMultiplicityCode n second := by
  have same:=(election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality _ _ first second).mp related
  apply election_UEE_ENTIRE_pointed_multiplicity_stock_ext
  · exact Subtype.ext same.2
  · apply Subtype.ext
    funext word
    exact congrArg (fun bag=>electionUEEBranchMultisetMultiplicity bag word.val) same.1

noncomputable def electionUEEPointedSetClassMultiplicityCode (n : Nat) :
    Quotient (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))→ElectionUEEPointedMultiplicityStock n :=
  Quotient.lift (electionUEEPointedSetMultiplicityCode n)
    (election_UEE_ENTIRE_pointed_SET_multiplicity_code_preserved_BY_WHOLE_selected_COMPONENT_GRAPH_ISOMORPHISM n)

theorem election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_INJECTIVE
    (n : Nat) (first second : Quotient (electionUEEPointedSetSourceIsomorphismSetoid (finListing n)))
    (same : electionUEEPointedSetClassMultiplicityCode n first=electionUEEPointedSetClassMultiplicityCode n second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      have words:=congrArg (fun data : ElectionUEEPointedMultiplicityStock n=>data.fst.val) same
      have counts:=congrArg (fun data : ElectionUEEPointedMultiplicityStock n=>data.snd.val) same
      let firstBag:{bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}:=
        ⟨electionUEEPointedSetSourceBag (finListing n) first,election_UEE_ENTIRE_pointed_SET_genuine_BAG_weight_IS_ENTIRE_original_PRIVATE_population n first⟩
      let secondBag:{bag : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight bag=n}:=
        ⟨electionUEEPointedSetSourceBag (finListing n) second,election_UEE_ENTIRE_pointed_SET_genuine_BAG_weight_IS_ENTIRE_original_PRIVATE_population n second⟩
      have encoded:(electionUEEMultisetCappedMultiplicityLabels n n (Nat.le_refl n)).forward firstBag=
          (electionUEEMultisetCappedMultiplicityLabels n n (Nat.le_refl n)).forward secondBag:=counts
      have bags:=congrArg Subtype.val (label_iso_injective (electionUEEMultisetCappedMultiplicityLabels n n (Nat.le_refl n)) encoded)
      apply Quotient.sound
      exact (election_UEE_ENTIRE_pointed_SET_WHOLE_original_GRAPH_ISOMORPHISM_IFF_genuine_BAG_AND_selected_WORD_equality _ _ first second).mpr ⟨bags,words⟩

/-- EVERY independent positive word multiplicity is realized on the
SAME original stock. Neither the selected graph nor a realizability
premise is stored in the independent target. -/
theorem election_UEE_ENTIRE_EVERY_independent_positive_WORD_multiplicity_has_genuine_pointed_WHOLE_GRAPH_realization
    (n : Nat) (data : ElectionUEEPointedMultiplicityStock n) :
    ∃ source : ElectionUEEPointedSetSource (finListing n),electionUEEPointedSetMultiplicityCode n source=data := by
  let bag:=electionUEECappedMultiplicityMultisetCode n n data.snd.val
  have weight:electionUEEBranchClassMultisetWeight bag.val=(finListing n).elements.length:=bag.property.trans (fin_listing_length n).symm
  obtain ⟨graph,recovers⟩:=election_UEE_ENTIRE_EVERY_weight_valid_BRANCH_MULTISET_realized_BY_original_ROOTED_GRAPH_on_SAME_stock (finListing n) bag.val weight
  let source:=(electionUEEOriginalRootedSetSequenceGraphLabels (finListing n)).forward graph
  let family:=electionUEERootedSetBranchWordFamily (finListing n) source
  have encoded:(electionUEEMultisetCappedMultiplicityLabels n n (Nat.le_refl n)).forward bag=data.snd.val:=
    (electionUEEMultisetCappedMultiplicityLabels n n (Nat.le_refl n)).right_inverse data.snd.val
  have atWord:electionUEEBranchMultisetMultiplicity bag.val data.fst.val=data.snd.val.val data.fst:=
    congrArg (fun vector : ElectionUEEBranchCappedMultiplicityVectors n n=>vector.val data.fst) encoded
  have positive:0<electionUEEBranchFamilyMultiplicity family data.fst.val:=by
    have exactCount:electionUEEBranchFamilyMultiplicity family data.fst.val=data.snd.val.val data.fst:=
      (congrArg (fun multiset=>electionUEEBranchMultisetMultiplicity multiset data.fst.val) recovers).trans atWord
    have available:=data.snd.property
    omega
  obtain ⟨selected,word⟩:=election_UEE_ENTIRE_POSITIVE_actual_BRANCH_family_multiplicity_supplies_genuine_selected_SLOT family data.fst.val positive
  refine ⟨⟨source,selected⟩,?_⟩
  apply election_UEE_ENTIRE_pointed_multiplicity_stock_ext
  · exact Subtype.ext word
  · apply Subtype.ext
    funext w
    exact (congrArg (fun multiset=>electionUEEBranchMultisetMultiplicity multiset w.val) recovers).trans
      (congrArg (fun vector : ElectionUEEBranchCappedMultiplicityVectors n n=>vector.val w) encoded)

theorem election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_SURJECTIVE
    (n : Nat) (data : ElectionUEEPointedMultiplicityStock n) :
    ∃ graph : Quotient (electionUEEPointedSetSourceIsomorphismSetoid (finListing n)),
      electionUEEPointedSetClassMultiplicityCode n graph=data := by
  obtain ⟨source,same⟩:=election_UEE_ENTIRE_EVERY_independent_positive_WORD_multiplicity_has_genuine_pointed_WHOLE_GRAPH_realization n data
  exact ⟨Quotient.mk _ source,same⟩

noncomputable def electionUEEPointedSetClassMultiplicityLabels (n : Nat) :
    LabelIso (Quotient (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))) (ElectionUEEPointedMultiplicityStock n) where
  forward:=electionUEEPointedSetClassMultiplicityCode n
  backward data:=Classical.choose (election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_SURJECTIVE n data)
  left_inverse graph:=election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_INJECTIVE n _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_SURJECTIVE n
      (electionUEEPointedSetClassMultiplicityCode n graph)))
  right_inverse data:=Classical.choose_spec (election_UEE_ENTIRE_pointed_WHOLE_GRAPH_CLASS_multiplicity_code_IS_SURJECTIVE n data)

noncomputable def electionUEEPointedSetSourceListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionUEEPointedSetSource vertices) :=
  sigmaListing (electionUEEIndependentRootedSetSequenceSourceListing vertices) (fun source=>quotientListing vertices source.fst)

noncomputable def electionUEEPointedMultiplicityStockListing (n : Nat) : FiniteListing (ElectionUEEPointedMultiplicityStock n) :=
  sigmaListing (electionUEEBoundedBranchWordsListing n) (fun word=>
    subtypeListing (electionUEECappedMultiplicityVectorListing n n (Nat.le_refl n)) (fun counts=>1≤counts.val word))

/-- Exact selected-component WHOLE graph-class count, joined to the
complete independent copy-deletion stock and the genuine original A. -/
theorem election_UEE_ENTIRE_ALL_ORDER_pointed_WHOLE_GRAPH_CLASS_count_IS_ALL_original_WORD_TIMES_remaining_original_A
    (n : Nat) : finiteCardinality ⟨quotientListing (electionUEEPointedSetSourceListing (finListing n))
      (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))⟩=
      ((electionUEEBoundedBranchWordsListing n).elements.map (fun word=>
        electionUEEOriginalRootedUnlabeledNumber (n-electionUEEBranchClassWordWeight word.val))).sum := by
  let labels:=electionUEEPointedSetClassMultiplicityLabels n
  have moved:=cardinality_bijection ⟨quotientListing (electionUEEPointedSetSourceListing (finListing n))
    (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))⟩ ⟨electionUEEPointedMultiplicityStockListing n⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted:=cardinality_sigma (electionUEEBoundedBranchWordsListing n)
    (fun word=>⟨subtypeListing (electionUEECappedMultiplicityVectorListing n n (Nat.le_refl n)) (fun counts=>1≤counts.val word)⟩)
    ⟨electionUEEPointedMultiplicityStockListing n⟩
  refine moved.trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  have marginal:=election_UEE_ENTIRE_original_A_multiplicity_threshold_count_IS_EXACT_smaller_original_A n n (Nat.le_refl n) word 1
    (by simpa only [Nat.one_mul] using word.property)
  simpa only [Nat.one_mul] using marginal

/-- ALL-order original S/A convolution on the actual full class
stock of graphs with a selected deleted component. The remaining
incidence join is the actual root-block/component correspondence. -/
theorem election_UEE_ENTIRE_ALL_ORDER_pointed_WHOLE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution
    (n : Nat) : finiteCardinality ⟨quotientListing (electionUEEPointedSetSourceListing (finListing n))
      (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))⟩=
      NatPrefixSum (n+1) (fun d=>electionUEEOriginalBranchUnlabeledNumber d*electionUEEOriginalRootedUnlabeledNumber (n-d)) := by
  rw [election_UEE_ENTIRE_ALL_ORDER_pointed_WHOLE_GRAPH_CLASS_count_IS_ALL_original_WORD_TIMES_remaining_original_A]
  let graded:=sigmaListing (finListing (n+1)) (fun d=>electionUEENonemptyChildWordsListing d.val)
  have moved:=weighted_sum_relabel (electionUEEBoundedBranchWordsListing n) graded (electionUEEBoundedBranchGradeLabels n)
    (fun word=>electionUEEOriginalRootedUnlabeledNumber (n-electionUEEBranchClassWordWeight word.val))
    (fun word=>electionUEEOriginalRootedUnlabeledNumber (n-word.fst.val)) (fun _=>rfl)
  refine moved.trans ?_
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  change (((electionUEENonemptyChildWordsListing d.val).elements.map (fun _=>electionUEEOriginalRootedUnlabeledNumber (n-d.val))).sum)=_
  rw [sum_map_constant]
  have size:(electionUEENonemptyChildWordsListing d.val).elements.length=electionUEEOriginalBranchUnlabeledNumber d.val:=
    (cardinality_from_listing ⟨electionUEENonemptyChildWordsListing d.val⟩ _).symm.trans
      (election_UEE_ENTIRE_original_UNLABELED_BRANCH_count_EQUALS_degree_indexed_ALL_NONEMPTY_WORD_count d.val).symm
  rw [size]

def electionUEEActualRootBlockIsoMove {U W : Type} {E : Sum Unit U→Sum Unit U→Prop} {F : Sum Unit W→Sum Unit W→Prop}
    (iso : GraphIso E F) (atRoot : iso.forward (Sum.inl ())=Sum.inl ())
    (B : ElectionAVActualRootSupportBlock E) : ElectionAVActualRootSupportBlock F :=
  ⟨⟨(fun w=>B.val.val (iso.backward w)),
    election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport iso B.val.property.1,by
      obtain ⟨a,b,first,last,different⟩:=B.val.property.2
      exact ⟨iso.forward a,iso.forward b,by simpa only [iso.left_inverse] using first,
        by simpa only [iso.left_inverse] using last,fun same=>different (iso_injective iso same)⟩⟩,by
    change B.val.val (iso.backward (Sum.inl ()))
    have back:(iso.backward (Sum.inl ()))=Sum.inl ():=
      (congrArg iso.backward atRoot).symm.trans (iso.left_inverse (Sum.inl ()))
    rw [back]
    exact B.property⟩

theorem election_UEE_ENTIRE_original_ROOTED_GRAPH_ISOMORPHISM_preserves_actual_deleted_PARTITION
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W)
    (iso : GraphIso first.val second.val) (atRoot : iso.forward (Sum.inl ())=Sum.inl ()) :
    ∀ a b,(electionAVOriginalRootDeletedPartition first.val).r a b↔
      (electionAVOriginalRootDeletedPartition second.val).r
        ((electionUEERootedIsoPrivateLabels iso atRoot).forward a) ((electionUEERootedIsoPrivateLabels iso atRoot).forward b) := by
  let left:=(electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward first
  let right:=(electionUEEOriginalRootedSetSequenceGraphLabels targets).forward second
  let labels:=electionUEERootedIsoPrivateLabels iso atRoot
  have edges:∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward left).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward right).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b):=by
    intro a b
    have l:=(electionUEEOriginalRootedSetSequenceGraphLabels vertices).left_inverse first
    have r:=(electionUEEOriginalRootedSetSequenceGraphLabels targets).left_inverse second
    change ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward
      ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward first)).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).forward second)).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b)
    rw [l,r]
    simpa only [labels,election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX] using iso.edge_iff a b
  exact election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_FORCES_independent_SET_partition vertices targets left right labels edges

noncomputable def electionUEEActualRootedComponentIsoLabels
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W)
    (iso : GraphIso first.val second.val) (atRoot : iso.forward (Sum.inl ())=Sum.inl ()) :
    LabelIso (Quotient (electionAVOriginalRootDeletedPartition first.val)) (Quotient (electionAVOriginalRootDeletedPartition second.val)) :=
  electionUEERootPartitionBlockLabels _ _ (electionUEERootedIsoPrivateLabels iso atRoot)
    (election_UEE_ENTIRE_original_ROOTED_GRAPH_ISOMORPHISM_preserves_actual_deleted_PARTITION vertices targets first second iso atRoot)

theorem election_UEE_ENTIRE_actual_ROOT_BLOCK_membership_preserving_GRAPH_ISOMORPHISM_preserves_selected_COMPONENT
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W)
    (iso : GraphIso first.val second.val) (atRoot : iso.forward (Sum.inl ())=Sum.inl ())
    (B : ElectionAVActualRootSupportBlock first.val) (D : ElectionAVActualRootSupportBlock second.val)
    (members : ∀ v,B.val.val v↔D.val.val (iso.forward v)) :
    (electionUEEActualRootedComponentIsoLabels vertices targets first second iso atRoot).forward
      (electionAVActualRootBlockComponent first.val B)=electionAVActualRootBlockComponent second.val D := by
  obtain ⟨u,member⟩:=election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member first.val B
  have target:=(members (Sum.inr u)).mp member
  rw [←election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX iso atRoot (Sum.inr u)] at target
  change D.val.val (Sum.inr ((electionUEERootedIsoPrivateLabels iso atRoot).forward u)) at target
  rw [←election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT first.val B u member]
  exact election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT second.val D _ target

theorem election_UEE_ENTIRE_actual_ROOT_BLOCK_membership_preserving_GRAPH_ISOMORPHISM_preserves_WHOLE_COMPONENT_CELL
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W)
    (iso : GraphIso first.val second.val) (atRoot : iso.forward (Sum.inl ())=Sum.inl ())
    (B : ElectionAVActualRootSupportBlock first.val) (D : ElectionAVActualRootSupportBlock second.val)
    (members : ∀ v,B.val.val v↔D.val.val (iso.forward v)) :
    ∀ v,electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition first.val) (electionAVActualRootBlockComponent first.val B) v↔
      electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition second.val) (electionAVActualRootBlockComponent second.val D) (iso.forward v) := by
  let components:=electionUEEActualRootedComponentIsoLabels vertices targets first second iso atRoot
  have chosen:components.forward (electionAVActualRootBlockComponent first.val B)=electionAVActualRootBlockComponent second.val D:=
    election_UEE_ENTIRE_actual_ROOT_BLOCK_membership_preserving_GRAPH_ISOMORPHISM_preserves_selected_COMPONENT vertices targets first second iso atRoot B D members
  intro v
  rw [←election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX iso atRoot v]
  cases v with
  | inl p=>exact Iff.rfl
  | inr u=>
    change Quotient.mk (electionAVOriginalRootDeletedPartition first.val) u=electionAVActualRootBlockComponent first.val B↔
      components.forward (Quotient.mk (electionAVOriginalRootDeletedPartition first.val) u)=electionAVActualRootBlockComponent second.val D
    rw [←chosen]
    exact ⟨congrArg components.forward,fun same=>label_iso_injective components same⟩

/-- Actual root blocks and actual deleted components carry EXACTLY
the same mark through a whole original graph isomorphism. Both
directions are derived from original paths and maximal proper blocks. -/
theorem election_UEE_ENTIRE_original_ROOT_BLOCK_preserving_GRAPH_ISOMORPHISM_IFF_WHOLE_selected_COMPONENT_preservation
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W)
    (iso : GraphIso first.val second.val) (atRoot : iso.forward (Sum.inl ())=Sum.inl ())
    (B : ElectionAVActualRootSupportBlock first.val) (D : ElectionAVActualRootSupportBlock second.val) :
    (∀ v,B.val.val v↔D.val.val (iso.forward v))↔
    ∀ v,electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition first.val) (electionAVActualRootBlockComponent first.val B) v↔
      electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition second.val) (electionAVActualRootBlockComponent second.val D) (iso.forward v) := by
  refine ⟨election_UEE_ENTIRE_actual_ROOT_BLOCK_membership_preserving_GRAPH_ISOMORPHISM_preserves_WHOLE_COMPONENT_CELL
    vertices targets first second iso atRoot B D,?_⟩
  intro selected
  let moved:=electionUEEActualRootBlockIsoMove iso atRoot B
  have literal:∀ v,B.val.val v↔moved.val.val (iso.forward v):=by
    intro v
    change B.val.val v↔B.val.val (iso.backward (iso.forward v))
    rw [iso.left_inverse]
  have transported:=election_UEE_ENTIRE_actual_ROOT_BLOCK_membership_preserving_GRAPH_ISOMORPHISM_preserves_WHOLE_COMPONENT_CELL
    vertices targets first second iso atRoot B moved literal
  obtain ⟨u,member⟩:=election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member first.val B
  have inCell:electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition first.val) (electionAVActualRootBlockComponent first.val B) (Sum.inr u):=
    election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT first.val B u member
  have target:=(selected (Sum.inr u)).mp inCell
  have actual:=(transported (Sum.inr u)).mp inCell
  rw [←election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX iso atRoot (Sum.inr u)] at target actual
  change Quotient.mk (electionAVOriginalRootDeletedPartition second.val) ((electionUEERootedIsoPrivateLabels iso atRoot).forward u)=
    electionAVActualRootBlockComponent second.val D at target
  change Quotient.mk (electionAVOriginalRootDeletedPartition second.val) ((electionUEERootedIsoPrivateLabels iso atRoot).forward u)=
    electionAVActualRootBlockComponent second.val moved at actual
  have same:=election_AV_incidence_product_ENTIRE_actual_ROOT_BLOCK_to_deleted_COMPONENT_INJECTIVE second.val second.property.2.1 moved D
    (actual.symm.trans target)
  simpa only [same] using literal

abbrev ElectionUEECanonicalRootIncidenceGraph (U : Type) :=
  Σ graph : ElectionUEEOriginalRootedGraph U,ElectionAVActualRootSupportBlock graph.val

def electionUEECanonicalRootIncidenceIsomorphismSetoid (U : Type) : Setoid (ElectionUEECanonicalRootIncidenceGraph U) where
  r first second:=∃ iso : GraphIso first.fst.val second.fst.val,iso.forward (Sum.inl ())=Sum.inl () ∧
    ∀ v,first.snd.val.val v↔second.snd.val.val (iso.forward v)
  iseqv:=⟨fun graph=>⟨GraphIso.refl graph.fst.val,rfl,fun _=>Iff.rfl⟩,
    (by
      rintro first second ⟨iso,root,members⟩
      refine ⟨iso.symm,(congrArg iso.backward root).symm.trans (iso.left_inverse (Sum.inl ())),?_⟩
      intro v
      change second.snd.val.val v↔first.snd.val.val (iso.backward v)
      have old:=members (iso.backward v)
      simpa only [iso.right_inverse] using old.symm),
    (by
      rintro first second third ⟨left,rootLeft,membersLeft⟩ ⟨right,rootRight,membersRight⟩
      exact ⟨left.trans right,(congrArg right.forward rootLeft).trans rootRight,
        fun v=>(membersLeft v).trans (membersRight (left.forward v))⟩)⟩

noncomputable def electionUEECanonicalRootIncidenceGraphListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionUEECanonicalRootIncidenceGraph U) :=
  sigmaListing (electionUEEOriginalRootedGraphListing vertices) (fun graph=>
    subtypeListing (electionAVActualProperSupportBlockListing (sumListing unitListing vertices) graph.val)
      (fun B=>B.val (Sum.inl ())))

abbrev ElectionUEERootBlockSetSource {U : Type} (vertices : FiniteListing U) :=
  Σ source : ElectionUEEOriginalRootedSetSequenceSource vertices,
    ElectionAVActualRootSupportBlock ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val

noncomputable def electionUEERootBlockSetSourceGraphLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEERootBlockSetSource vertices) (ElectionUEECanonicalRootIncidenceGraph U) :=
  dependentSigmaReindexLabels (electionUEEOriginalRootedSetSequenceGraphLabels vertices).symm
    (fun graph : ElectionUEEOriginalRootedGraph U=>ElectionAVActualRootSupportBlock graph.val)

noncomputable def electionUEERootBlockSetSourceIsomorphismSetoid {U : Type} (vertices : FiniteListing U) :
    Setoid (ElectionUEERootBlockSetSource vertices) where
  r first second:=(electionUEECanonicalRootIncidenceIsomorphismSetoid U).r
    ((electionUEERootBlockSetSourceGraphLabels vertices).forward first) ((electionUEERootBlockSetSourceGraphLabels vertices).forward second)
  iseqv:=⟨fun _=>(electionUEECanonicalRootIncidenceIsomorphismSetoid U).iseqv.refl _,
    fun related=>(electionUEECanonicalRootIncidenceIsomorphismSetoid U).iseqv.symm related,
    fun first second=>(electionUEECanonicalRootIncidenceIsomorphismSetoid U).iseqv.trans first second⟩

def electionUEEQuotientPartitionEqualityLabels {U : Type} {first second : Setoid U} (same : first=second) :
    LabelIso (Quotient first) (Quotient second) := by
  cases same
  exact LabelIso.identity _

theorem election_UEE_ENTIRE_partition_equality_transports_EVERY_original_CELL_member
    {U : Type} {first second : Setoid U} (same : first=second) (C : Quotient first) (v : Sum Unit U) :
    electionAVRootPartitionCell first C v↔
      electionAVRootPartitionCell second ((electionUEEQuotientPartitionEqualityLabels same).forward C) v := by
  cases same
  exact Iff.rfl

noncomputable def electionUEERootBlockSetSourceComponentFibreLabels {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEOriginalRootedSetSequenceSource vertices) :
    LabelIso (ElectionAVActualRootSupportBlock ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val)
      (Quotient source.fst) :=
  (electionAVActualRootBlockComponentLabels vertices ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).property.2.1).trans
    (electionUEEQuotientPartitionEqualityLabels
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_partition_IS_actual_original_deleted_COMPONENTS vertices source))

noncomputable def electionUEERootBlockSetSourcePointedLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEERootBlockSetSource vertices) (ElectionUEEPointedSetSource vertices) :=
  sigmaFiberwiseLabels _ _ (electionUEERootBlockSetSourceComponentFibreLabels vertices)

theorem election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_component_code_recovers_WHOLE_original_CELL
    {U : Type} (vertices : FiniteListing U) (source : ElectionUEEOriginalRootedSetSequenceSource vertices)
    (B : ElectionAVActualRootSupportBlock ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val) (v : Sum Unit U) :
    electionAVRootPartitionCell source.fst ((electionUEERootBlockSetSourceComponentFibreLabels vertices source).forward B) v↔
      electionAVRootPartitionCell
        (electionAVOriginalRootDeletedPartition ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val)
        (electionAVActualRootBlockComponent ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val B) v :=
  (election_UEE_ENTIRE_partition_equality_transports_EVERY_original_CELL_member
    (election_UEE_ENTIRE_independent_SET_SEQUENCE_partition_IS_actual_original_deleted_COMPONENTS vertices source) _ v).symm

theorem election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_GRAPH_ISOMORPHISM_IFF_pointed_COMPONENT_GRAPH_ISOMORPHISM
    {U : Type} (vertices : FiniteListing U) (first second : ElectionUEERootBlockSetSource vertices) :
    (electionUEERootBlockSetSourceIsomorphismSetoid vertices).r first second↔
      (electionUEEPointedSetSourceIsomorphismSetoid vertices).r
        ((electionUEERootBlockSetSourcePointedLabels vertices).forward first) ((electionUEERootBlockSetSourcePointedLabels vertices).forward second) := by
  constructor
  · rintro ⟨iso,root,members⟩
    have physical:=(election_UEE_ENTIRE_original_ROOT_BLOCK_preserving_GRAPH_ISOMORPHISM_IFF_WHOLE_selected_COMPONENT_preservation
      vertices vertices ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first.fst)
      ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward second.fst) iso root first.snd second.snd).mp members
    refine ⟨iso,root,?_⟩
    intro v
    exact (election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_component_code_recovers_WHOLE_original_CELL vertices first.fst first.snd v).trans
      ((physical v).trans (election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_component_code_recovers_WHOLE_original_CELL vertices second.fst second.snd (iso.forward v)).symm)
  · rintro ⟨iso,root,cells⟩
    refine ⟨iso,root,?_⟩
    apply (election_UEE_ENTIRE_original_ROOT_BLOCK_preserving_GRAPH_ISOMORPHISM_IFF_WHOLE_selected_COMPONENT_preservation
      vertices vertices ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first.fst)
      ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward second.fst) iso root first.snd second.snd).mpr
    intro v
    exact (election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_component_code_recovers_WHOLE_original_CELL vertices first.fst first.snd v).symm.trans
      ((cells v).trans (election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_component_code_recovers_WHOLE_original_CELL vertices second.fst second.snd (iso.forward v)))

def electionUEECompatiblePhysicalQuotientLabels {X Y : Type} (labels : LabelIso X Y) (first : Setoid X) (second : Setoid Y)
    (compatible : ∀ a b,first.r a b↔second.r (labels.forward a) (labels.forward b)) :
    LabelIso (Quotient first) (Quotient second) where
  forward:=Quotient.lift (fun graph=>Quotient.mk second (labels.forward graph))
    (fun a b related=>Quotient.sound ((compatible a b).mp related))
  backward:=Quotient.lift (fun graph=>Quotient.mk first (labels.backward graph)) (by
    intro a b related
    apply Quotient.sound
    apply (compatible (labels.backward a) (labels.backward b)).mpr
    simpa only [labels.right_inverse] using related)
  left_inverse:=by
    intro graph
    induction graph using Quotient.inductionOn with
    | h graph=>exact congrArg (Quotient.mk first) (labels.left_inverse graph)
  right_inverse:=by
    intro graph
    induction graph using Quotient.inductionOn with
    | h graph=>exact congrArg (Quotient.mk second) (labels.right_inverse graph)

noncomputable def electionUEERootBlockSetSourceGraphClassLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (Quotient (electionUEERootBlockSetSourceIsomorphismSetoid vertices))
      (Quotient (electionUEECanonicalRootIncidenceIsomorphismSetoid U)) :=
  electionUEECompatiblePhysicalQuotientLabels (electionUEERootBlockSetSourceGraphLabels vertices) _ _ (fun _ _=>Iff.rfl)

noncomputable def electionUEERootBlockSetSourcePointedClassLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (Quotient (electionUEERootBlockSetSourceIsomorphismSetoid vertices))
      (Quotient (electionUEEPointedSetSourceIsomorphismSetoid vertices)) :=
  electionUEECompatiblePhysicalQuotientLabels (electionUEERootBlockSetSourcePointedLabels vertices) _ _
    (election_UEE_ENTIRE_actual_ROOT_BLOCK_SET_source_GRAPH_ISOMORPHISM_IFF_pointed_COMPONENT_GRAPH_ISOMORPHISM vertices)

/-- BOTH complete original fixed-parent incidence graph-class/pointed
SET-class maps. Every actual proper block, component, arc and root is
retained; no grammar or target counting identity is assumed. -/
noncomputable def electionUEECanonicalRootIncidencePointedClassLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (Quotient (electionUEECanonicalRootIncidenceIsomorphismSetoid U))
      (Quotient (electionUEEPointedSetSourceIsomorphismSetoid vertices)) :=
  (electionUEERootBlockSetSourceGraphClassLabels vertices).symm.trans (electionUEERootBlockSetSourcePointedClassLabels vertices)

/-- Actual ORIGINAL root-incident-block graph classes, with BOTH
global class maps and every physical population, give the genuine
S*A coefficient convolution. Arbitrary-root normalization is separate. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_FIXED_PARENT_INCIDENCE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution
    (n : Nat) : finiteCardinality ⟨quotientListing (electionUEECanonicalRootIncidenceGraphListing (finListing n))
      (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n))⟩=
      NatPrefixSum (n+1) (fun d=>electionUEEOriginalBranchUnlabeledNumber d*electionUEEOriginalRootedUnlabeledNumber (n-d)) := by
  let labels:=electionUEECanonicalRootIncidencePointedClassLabels (finListing n)
  have moved:=cardinality_bijection ⟨quotientListing (electionUEECanonicalRootIncidenceGraphListing (finListing n))
    (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n))⟩
    ⟨quotientListing (electionUEEPointedSetSourceListing (finListing n)) (electionUEEPointedSetSourceIsomorphismSetoid (finListing n))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.trans (election_UEE_ENTIRE_ALL_ORDER_pointed_WHOLE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution n)

structure ElectionUEEIncidenceCanonicalRealization {V : Type} (n : Nat) (data : ElectionUEEOriginalIncidenceMarkedGraph V) where
  target : ElectionUEECanonicalRootIncidenceGraph (Fin n)
  iso : GraphIso data.val.fst.fst.val target.fst.val
  root : iso.forward data.val.snd=Sum.inl ()
  members : ∀ v,data.val.fst.snd.val v↔target.snd.val.val (iso.forward v)

/-- The actual physical root and EVERY proper-block member are
retained when the entire original graph is placed on the canonical
root-plus-private stock. No class representative is discarded. -/
noncomputable def electionUEEIncidenceCanonicalRealization {V : Type} (vertices : FiniteListing V)
    (n : Nat) (size : vertices.elements.length=n+1) (data : ElectionUEEOriginalIncidenceMarkedGraph V) :
    ElectionUEEIncidenceCanonicalRealization n data := by
  let stock:=sumListing unitListing (finListing n)
  have targetSize:stock.elements.length=n+1:=by
    simp only [stock,sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
    omega
  let labels:=equalSizeRootedLabelIso vertices stock (size.trans targetSize.symm) data.val.snd (Sum.inl ())
  have root:labels.forward data.val.snd=Sum.inl ():=equal_size_rooted_labels vertices stock (size.trans targetSize.symm)
  let graph:ElectionUEEOriginalRootedGraph (Fin n):=⟨transportedRelation labels data.val.fst.fst.val,
    (fun v=>data.val.fst.fst.property.1 (labels.backward v)),
    election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM vertices stock
      (transportedRelationIso labels data.val.fst.fst.val) data.val.fst.fst.property.1 data.val.fst.fst.property.2⟩
  let block:ElectionActualProperSupportBlock graph.val:=⟨fun v=>data.val.fst.snd.val (labels.backward v),
    election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport (transportedRelationIso labels data.val.fst.fst.val) data.val.fst.snd.property.1,by
      obtain ⟨a,b,first,last,different⟩:=data.val.fst.snd.property.2
      exact ⟨labels.forward a,labels.forward b,by simpa only [labels.left_inverse] using first,
        by simpa only [labels.left_inverse] using last,fun same=>different (label_iso_injective labels same)⟩⟩
  have contains:block.val (Sum.inl ()):=by
    have backward:labels.backward (Sum.inl ())=data.val.snd:=
      (congrArg labels.backward root).symm.trans (labels.left_inverse data.val.snd)
    change data.val.fst.snd.val (labels.backward (Sum.inl ()))
    rw [backward]
    exact data.property
  exact {
    target:=⟨graph,⟨block,contains⟩⟩
    iso:=transportedRelationIso labels data.val.fst.fst.val
    root:=root
    members:=fun v=>by
      change data.val.fst.snd.val v↔data.val.fst.snd.val (labels.backward (labels.forward v))
      rw [labels.left_inverse]}

theorem election_UEE_ENTIRE_arbitrary_ROOT_normalization_preserves_AND_reflects_WHOLE_INCIDENCE_GRAPH_ISOMORPHISM
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (n : Nat)
    (firstSize : vertices.elements.length=n+1) (secondSize : targets.elements.length=n+1)
    (first : ElectionUEEOriginalIncidenceMarkedGraph V) (second : ElectionUEEOriginalIncidenceMarkedGraph W) :
    (∃ iso : GraphIso first.val.fst.fst.val second.val.fst.fst.val,
      iso.forward first.val.snd=second.val.snd ∧ ∀ v,first.val.fst.snd.val v↔second.val.fst.snd.val (iso.forward v))↔
    (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n)).r
      (electionUEEIncidenceCanonicalRealization vertices n firstSize first).target
      (electionUEEIncidenceCanonicalRealization targets n secondSize second).target := by
  let left:=electionUEEIncidenceCanonicalRealization vertices n firstSize first
  let right:=electionUEEIncidenceCanonicalRealization targets n secondSize second
  have leftBack:left.iso.backward (Sum.inl ())=first.val.snd:=
    (congrArg left.iso.backward left.root).symm.trans (left.iso.left_inverse first.val.snd)
  have rightBack:right.iso.backward (Sum.inl ())=second.val.snd:=
    (congrArg right.iso.backward right.root).symm.trans (right.iso.left_inverse second.val.snd)
  constructor
  · rintro ⟨iso,root,members⟩
    let joined:=(left.iso.symm.trans iso).trans right.iso
    refine ⟨joined,?_,?_⟩
    · change right.iso.forward (iso.forward (left.iso.backward (Sum.inl ())))=Sum.inl ()
      rw [leftBack,root,right.root]
    · intro v
      change left.target.snd.val.val v↔right.target.snd.val.val (right.iso.forward (iso.forward (left.iso.backward v)))
      have source:first.val.fst.snd.val (left.iso.backward v)↔left.target.snd.val.val v:=by
        have exactMembers:=left.members (left.iso.backward v)
        simpa only [left.iso.right_inverse] using exactMembers
      exact source.symm.trans ((members (left.iso.backward v)).trans (right.members (iso.forward (left.iso.backward v))))
  · rintro ⟨iso,root,members⟩
    let joined:=(left.iso.trans iso).trans right.iso.symm
    refine ⟨joined,?_,?_⟩
    · change right.iso.backward (iso.forward (left.iso.forward first.val.snd))=second.val.snd
      rw [left.root,root,rightBack]
    · intro v
      change first.val.fst.snd.val v↔second.val.fst.snd.val (right.iso.backward (iso.forward (left.iso.forward v)))
      have target:second.val.fst.snd.val (right.iso.backward (iso.forward (left.iso.forward v)))↔
          right.target.snd.val.val (iso.forward (left.iso.forward v)):=by
        have exactMembers:=right.members (right.iso.backward (iso.forward (left.iso.forward v)))
        simpa only [right.iso.right_inverse] using exactMembers
      exact (left.members v).trans ((members (left.iso.forward v)).trans target.symm)

noncomputable def electionUEEOriginalIncidenceCanonicalClassCode {V : Type} (vertices : FiniteListing V)
    (n : Nat) (size : vertices.elements.length=n+1) :
    Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices)→
      Quotient (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n)) :=
  Quotient.lift (fun data=>Quotient.mk _ (electionUEEIncidenceCanonicalRealization vertices n size data).target) (by
    intro first second related
    apply Quotient.sound
    exact (election_UEE_ENTIRE_arbitrary_ROOT_normalization_preserves_AND_reflects_WHOLE_INCIDENCE_GRAPH_ISOMORPHISM
      vertices vertices n size size first second).mp related)

theorem election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_INJECTIVE
    {V : Type} (vertices : FiniteListing V) (n : Nat) (size : vertices.elements.length=n+1)
    (first second : Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices))
    (same : electionUEEOriginalIncidenceCanonicalClassCode vertices n size first=electionUEEOriginalIncidenceCanonicalClassCode vertices n size second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      apply (election_UEE_ENTIRE_arbitrary_ROOT_normalization_preserves_AND_reflects_WHOLE_INCIDENCE_GRAPH_ISOMORPHISM vertices vertices n size size first second).mpr
      exact Quotient.exact same

/-- EVERY canonical-root incidence class has a genuine original
arbitrary-root representative on the requested SAME physical stock. -/
theorem election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_SURJECTIVE
    {V : Type} (vertices : FiniteListing V) (n : Nat) (size : vertices.elements.length=n+1)
    (target : Quotient (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n))) :
    ∃ graph : Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices),
      electionUEEOriginalIncidenceCanonicalClassCode vertices n size graph=target := by
  induction target using Quotient.inductionOn with
  | h data=>
    let stock:=sumListing unitListing (finListing n)
    have population:stock.elements.length=vertices.elements.length:=by
      simp only [stock,sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil,fin_listing_length]
      omega
    let labels:=equalSizeLabelIso stock vertices population
    let graph:ElectionUEEOriginalUnmarkedGraph V:=⟨transportedRelation labels data.fst.val,
      (fun v=>data.fst.property.1 (labels.backward v)),
      election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM stock vertices
        (transportedRelationIso labels data.fst.val) data.fst.property.1 data.fst.property.2⟩
    let block:ElectionActualProperSupportBlock graph.val:=⟨fun v=>data.snd.val.val (labels.backward v),
      election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport (transportedRelationIso labels data.fst.val) data.snd.val.property.1,by
        obtain ⟨a,b,first,last,different⟩:=data.snd.val.property.2
        exact ⟨labels.forward a,labels.forward b,by simpa only [labels.left_inverse] using first,
          by simpa only [labels.left_inverse] using last,fun same=>different (label_iso_injective labels same)⟩⟩
    let original:ElectionUEEOriginalIncidenceMarkedGraph V:=⟨(⟨graph,block⟩,labels.forward (Sum.inl ())),by
      change data.snd.val.val (labels.backward (labels.forward (Sum.inl ())))
      rw [labels.left_inverse]
      exact data.snd.property⟩
    let normalized:=electionUEEIncidenceCanonicalRealization vertices n size original
    let back:GraphIso graph.val data.fst.val:=(transportedRelationIso labels data.fst.val).symm
    let iso:=normalized.iso.symm.trans back
    refine ⟨Quotient.mk _ original,Quotient.sound ⟨iso,?_,?_⟩⟩
    · have rootBack:normalized.iso.backward (Sum.inl ())=original.val.snd:=
        (congrArg normalized.iso.backward normalized.root).symm.trans (normalized.iso.left_inverse original.val.snd)
      change labels.backward (normalized.iso.backward (Sum.inl ()))=Sum.inl ()
      rw [rootBack]
      exact labels.left_inverse (Sum.inl ())
    · intro v
      have source:original.val.fst.snd.val (normalized.iso.backward v)↔normalized.target.snd.val.val v:=by
        have exactMembers:=normalized.members (normalized.iso.backward v)
        simpa only [normalized.iso.right_inverse] using exactMembers
      exact source.symm

noncomputable def electionUEEOriginalIncidenceCanonicalClassLabels {V : Type} (vertices : FiniteListing V)
    (n : Nat) (size : vertices.elements.length=n+1) :
    LabelIso (Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid vertices))
      (Quotient (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n))) where
  forward:=electionUEEOriginalIncidenceCanonicalClassCode vertices n size
  backward target:=Classical.choose (election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_SURJECTIVE vertices n size target)
  left_inverse graph:=election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_INJECTIVE vertices n size _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_SURJECTIVE vertices n size
      (electionUEEOriginalIncidenceCanonicalClassCode vertices n size graph)))
  right_inverse target:=Classical.choose_spec (election_UEE_ENTIRE_original_INCIDENCE_GRAPH_CLASS_canonical_ROOT_code_IS_SURJECTIVE vertices n size target)

/-- The ENTIRE original arbitrary-root incidence class stock, used
in the original unrooted dissymmetry, has the exact genuine S*A count.
Both root-normalization maps and both global factor class maps are
proved; every actual original graph, mark and population is covered. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_INCIDENCE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution
    (n : Nat) : electionUEEOriginalIncidenceMarkedClassNumber (finListing (n+1))=
      NatPrefixSum (n+1) (fun d=>electionUEEOriginalBranchUnlabeledNumber d*electionUEEOriginalRootedUnlabeledNumber (n-d)) := by
  let labels:=electionUEEOriginalIncidenceCanonicalClassLabels (finListing (n+1)) n (fin_listing_length (n+1))
  have moved:=cardinality_bijection ⟨quotientListing (electionUEEOriginalIncidenceMarkedGraphListing (finListing (n+1)))
    (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid (finListing (n+1)))⟩
    ⟨quotientListing (electionUEECanonicalRootIncidenceGraphListing (finListing n)) (electionUEECanonicalRootIncidenceIsomorphismSetoid (Fin n))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.trans (election_UEE_ENTIRE_ALL_ORDER_original_FIXED_PARENT_INCIDENCE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution n)

abbrev ElectionUEEIndependentIncidenceProduct (n : Nat) :=
  Σ word : ElectionUEEBoundedBranchClassWords n,
    {atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=(n-electionUEEBranchClassWordWeight word.val)+1}

noncomputable def electionUEEPointedMultiplicityIndependentProductLabels (n : Nat) :
    LabelIso (ElectionUEEPointedMultiplicityStock n) (ElectionUEEIndependentIncidenceProduct n) :=
  sigmaFiberwiseLabels _ _ (fun word=>by
    let deletion:LabelIso {counts : ElectionUEEBranchCappedMultiplicityVectors n n//1≤counts.val word}
        (ElectionUEEBranchCappedMultiplicityVectors n (n-electionUEEBranchClassWordWeight word.val)):=by
      simpa only [Nat.one_mul] using electionUEEBranchMultiplicityDeletionLabels n n word 1
        (by simpa only [Nat.one_mul] using word.property)
    let rooted:=electionUEEOriginalRootedCappedMultiplicityLabels n (n-electionUEEBranchClassWordWeight word.val) (by omega)
    exact deletion.trans (rooted.symm.trans (electionUEECanonicalRootedAtomLabels (n-electionUEEBranchClassWordWeight word.val))))

/-- BOTH original incidence class/independent B-times-S maps. The
target stores ONLY an arbitrary actual rooted-child class and an
arbitrary nonempty branch word, with their exact combined population. -/
noncomputable def electionUEEOriginalIncidenceIndependentProductClassLabels (n : Nat) :
    LabelIso (Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid (finListing (n+1))))
      (ElectionUEEIndependentIncidenceProduct n) :=
  (electionUEEOriginalIncidenceCanonicalClassLabels (finListing (n+1)) n (fin_listing_length (n+1))).trans
    ((electionUEECanonicalRootIncidencePointedClassLabels (finListing n)).trans
      ((electionUEEPointedSetClassMultiplicityLabels n).trans (electionUEEPointedMultiplicityIndependentProductLabels n)))

noncomputable def electionUEEIndependentIncidenceProductListing (n : Nat) : FiniteListing (ElectionUEEIndependentIncidenceProduct n) :=
  sigmaListing (electionUEEBoundedBranchWordsListing n) (fun word=>
    electionUEEGradedChildClassListing ((n-electionUEEBranchClassWordWeight word.val)+1))

theorem election_UEE_ENTIRE_EVERY_independent_INCIDENCE_product_HAS_EXACT_original_full_population
    (n : Nat) (data : ElectionUEEIndependentIncidenceProduct n) :
    electionUEERootedChildClassWeight data.snd.val+electionUEEBranchClassWordWeight data.fst.val=n+1 := by
  have word:=data.fst.property
  have atom:=data.snd.property
  omega

theorem election_UEE_ENTIRE_ALL_ORDER_original_INCIDENCE_GRAPH_CLASS_count_IS_ALL_independent_B_TIMES_S_stock_count
    (n : Nat) : electionUEEOriginalIncidenceMarkedClassNumber (finListing (n+1))=
      finiteCardinality ⟨electionUEEIndependentIncidenceProductListing n⟩ := by
  let labels:=electionUEEOriginalIncidenceIndependentProductClassLabels n
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_original_INCIDENCE_graph_CLASS_count_EMPTY_population_IS_ZERO :
    electionUEEOriginalIncidenceMarkedClassNumber (finListing 0)=0 := by
  change finiteCardinality ⟨quotientListing (electionUEEOriginalIncidenceMarkedGraphListing (finListing 0))
    (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid (finListing 0))⟩=0
  apply cardinality_empty
  intro graph
  induction graph using Quotient.inductionOn with
  | h data=>exact Fin.elim0 data.val.snd

noncomputable def electionUEEOriginalIncidenceRationalSeries : RationalSeries :=
  fun n=>(electionUEEOriginalIncidenceMarkedClassNumber (finListing n) : Rat)

theorem election_UEE_ENTIRE_rational_CAUCHY_product_commutes (first second : RationalSeries) :
    rationalSeriesProduct first second=rationalSeriesProduct second first := by
  funext n
  have reverse: ((List.finRange (n+1)).map (fun i=>first i.val*second (n-i.val))).sum=
      ((List.finRange (n+1)).reverse.map (fun i=>first i.val*second (n-i.val))).sum:=by
    rw [List.map_reverse,List.sum_reverse]
  rw [List.finRange_reverse,List.map_map] at reverse
  refine reverse.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have index:(Fin.rev i).val=n-i.val:=by simp only [Fin.val_rev];omega
  have back:n-(n-i.val)=i.val:=by have bounded:=i.isLt;omega
  change first (Fin.rev i).val*second (n-(Fin.rev i).val)=second i.val*first (n-i.val)
  rw [index,back,Rat.mul_comm]

theorem election_UEE_ENTIRE_original_INCIDENCE_CLASS_rational_series_IS_genuine_S_TIMES_B :
    electionUEEOriginalIncidenceRationalSeries=rationalSeriesProduct electionUEEOriginalBranchRationalSeries electionUEEOriginalChildRationalSeries := by
  funext degree
  cases degree with
  | zero=>
    change (electionUEEOriginalIncidenceMarkedClassNumber (finListing 0) : Rat)=
      (electionUEEOriginalBranchUnlabeledNumber 0 : Rat)*electionUEEOriginalChildRationalSeries 0+0
    rw [election_UEE_ENTIRE_original_INCIDENCE_graph_CLASS_count_EMPTY_population_IS_ZERO,
      election_UEE_ENTIRE_original_BRANCH_and_NONEMPTY_WORD_zero_degree_counts_ARE_ZERO.1]
    simp only [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
  | succ n=>
    have counted:=congrArg (fun value : Nat=>(value : Rat))
      (election_UEE_ENTIRE_ALL_ORDER_original_INCIDENCE_GRAPH_CLASS_count_IS_genuine_original_S_A_convolution n)
    simp only [NatPrefixSum,election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map,Function.comp_def,Rat.natCast_mul] at counted
    refine counted.trans ?_
    rw [election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA,rationalSeriesProduct,List.finRange_succ_last]
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,Fin.val_castSucc,Fin.val_last,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_self,rationalSeriesShift,Rat.mul_zero,Rat.add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have index:n+1-i.val=(n-i.val)+1:=by have bound:=i.isLt;omega
    rw [index]
    rfl

/-- Exact ORIGINAL incidence term in the manuscript and literal UEE
source: B*SEQ>=1(B). Derived from BOTH whole graph/product class maps,
ALL physical populations, and the genuine original A/S coefficients. -/
theorem election_UEE_ENTIRE_original_INCIDENCE_CLASS_rational_series_IS_genuine_B_TIMES_S :
    electionUEEOriginalIncidenceRationalSeries=rationalSeriesProduct electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries :=
  election_UEE_ENTIRE_original_INCIDENCE_CLASS_rational_series_IS_genuine_S_TIMES_B.trans
    (election_UEE_ENTIRE_rational_CAUCHY_product_commutes _ _)

end

section
open Classical

/-- Independent finite directed cycle, colored by genuine complete rooted
UEE graph classes. Neither a whole assembled graph nor its grammar is stored. -/
structure ElectionUEEColoredProperCycle : Type 1 where
  carrier : Type
  vertices : FiniteListing carrier
  cycle : ElectionUEEOriginalCycleBlockGraph carrier
  atoms : carrier→ElectionUEERootedChildClass

def electionUEEColoredProperCycleSetoid : Setoid ElectionUEEColoredProperCycle where
  r first second:=∃ iso : GraphIso first.cycle.val second.cycle.val,
    ∀ i,first.atoms i=second.atoms (iso.forward i)
  iseqv:=⟨fun data=>⟨GraphIso.refl data.cycle.val,fun _=>rfl⟩,
    (by
      rintro first second ⟨iso,atoms⟩
      refine ⟨iso.symm,fun j=>?_⟩
      exact (congrArg second.atoms (iso.right_inverse j)).symm.trans (atoms (iso.backward j)).symm),
    (by
      rintro first second third ⟨left,atoms⟩ ⟨right,other⟩
      exact ⟨left.trans right,fun i=>(atoms i).trans (other (left.forward i))⟩)⟩

abbrev ElectionUEEColoredProperCycleClass:=Quotient electionUEEColoredProperCycleSetoid

abbrev ElectionUEEWholeMarkedGraftSource (V : Type):=
  {source : ElectionBlockTreeIndependentPhysicalSource V//ElectionOriginalUniqueEntryEdge source.snd.base ∧
    ∀ root,ElectionOriginalUniqueEntryEdge (source.snd.child root)}

/-- The previously proved whole physical graft inverses, with precisely
the direct original UEE graph-and-actual-proper-block domain. -/
noncomputable def electionUEEDirectOriginalMarkedGraftLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (ElectionUEEWholeMarkedGraftSource V) (ElectionUEEOriginalBlockMarkedGraph V) :=
  (electionUEEWholeOriginalMarkedGraphGraftLabels vertices).trans {
    forward graph:=⟨⟨graph.val.fst.val,graph.val.fst.property.1,graph.property⟩,graph.val.snd⟩
    backward graph:=⟨⟨⟨graph.fst.val,graph.fst.property.1,graph.fst.property.2.1,
      election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS vertices graph.fst.property.2⟩,graph.snd⟩,graph.fst.property.2⟩
    left_inverse graph:=by
      apply Subtype.ext
      exact election_block_tree_ENTIRE_original_marked_graph_ext _ _ rfl rfl
    right_inverse graph:=election_UEE_ENTIRE_original_BLOCK_marked_graph_ext _ graph rfl rfl}

noncomputable def electionUEEGraftChildData {V : Type} (vertices : FiniteListing V)
    (source : ElectionUEEWholeMarkedGraftSource V) (root : {v : V//source.val.fst.base v}) : ElectionUEEFiniteRootedGraph where
  carrier:=ElectionBlockTreePhysicalFibre source.val.fst root
  vertices:=subtypeListing vertices (fun v=>source.val.fst.owner v=root)
  root:=electionBlockTreePhysicalRoot source.val.fst root
  graph:=source.val.snd.child root
  loopless:=source.val.snd.childLoopless root
  uee:=source.property.2 root

noncomputable def electionUEEGraftColoredCycle {V : Type} (vertices : FiniteListing V)
    (source : ElectionUEEWholeMarkedGraftSource V) : ElectionUEEColoredProperCycle where
  carrier:={v : V//source.val.fst.base v}
  vertices:=subtypeListing vertices source.val.fst.base
  cycle:=⟨source.val.snd.base,source.val.snd.baseOriginal,source.property.1⟩
  atoms root:=Quotient.mk _ (electionUEEGraftChildData vertices source root)

/-- Every physical vertex belongs to exactly its independently supplied
owner fibre, including all original base roots. -/
def electionUEEGraftOwnerLabels {V : Type} (frame : ElectionBlockTreePhysicalFrame V) :
    LabelIso V (Sigma (ElectionBlockTreePhysicalFibre frame)) where
  forward v:=⟨frame.owner v,⟨v,rfl⟩⟩
  backward data:=data.snd.val
  left_inverse _:=rfl
  right_inverse data:=by
    rcases data with ⟨root,⟨v,same⟩⟩
    cases same
    rfl

/-- The entire physical owner equation follows from an actual whole
graph isomorphism preserving the actual marked block. -/
theorem election_UEE_ENTIRE_MARKED_graft_GRAPH_ISOMORPHISM_FORCES_EVERY_physical_OWNER
    {V W : Type} (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (iso : GraphIso (electionBlockTreePhysicalGraftGraph first.val.fst first.val.snd)
      (electionBlockTreePhysicalGraftGraph second.val.fst second.val.snd))
    (bases : ∀ v,first.val.fst.base v↔second.val.fst.base (iso.forward v)) :
    ∀ v,(second.val.fst.owner (iso.forward v)).val=iso.forward (first.val.fst.owner v).val := by
  intro v
  have natural:=election_AV_orbits_ENTIRE_actual_original_BLOCK_owner_TRANSPORT iso
    (election_block_tree_ENTIRE_independent_graft_STRONG first.val.fst first.val.snd)
    (election_block_tree_ENTIRE_independent_graft_STRONG second.val.fst second.val.snd)
    (election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block first.val.fst first.val.snd)
    (election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block second.val.fst second.val.snd) bases v
  have left:=election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners first.val.fst first.val.snd v
  have right:=election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners second.val.fst second.val.snd (iso.forward v)
  exact ((congrArg Subtype.val right).symm.trans natural).trans (congrArg iso.forward (congrArg Subtype.val left))

/-- Restrict the actual whole graph map to EVERY complete child fibre;
literal base and child restrictions recover every directed arc. -/
theorem election_UEE_ENTIRE_MARKED_graft_GRAPH_ISOMORPHISM_DERIVES_independent_COLORED_CYCLE_isomorphism
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W)
    (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (iso : GraphIso (electionBlockTreePhysicalGraftGraph first.val.fst first.val.snd)
      (electionBlockTreePhysicalGraftGraph second.val.fst second.val.snd))
    (bases : ∀ v,first.val.fst.base v↔second.val.fst.base (iso.forward v)) :
    electionUEEColoredProperCycleSetoid.r (electionUEEGraftColoredCycle vertices first)
      (electionUEEGraftColoredCycle targets second) := by
  let labels:LabelIso V W:=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  let base:=restrictedLabelIso labels first.val.fst.base second.val.fst.base bases
  have owners:=election_UEE_ENTIRE_MARKED_graft_GRAPH_ISOMORPHISM_FORCES_EVERY_physical_OWNER first second iso bases
  let baseIso:GraphIso first.val.snd.base second.val.snd.base:={
    forward:=base.forward,backward:=base.backward,left_inverse:=base.left_inverse,right_inverse:=base.right_inverse
    edge_iff a b:=
      (election_block_tree_ENTIRE_independent_graft_BASE_restriction first.val.fst first.val.snd a b).symm.trans
        ((iso.edge_iff a.val b.val).trans
          (election_block_tree_ENTIRE_independent_graft_BASE_restriction second.val.fst second.val.snd (base.forward a) (base.forward b)))}
  refine ⟨baseIso,fun root=>?_⟩
  let child:=restrictedLabelIso labels (fun v=>first.val.fst.owner v=root)
    (fun w=>second.val.fst.owner w=base.forward root) (by
      intro v
      constructor
      · intro same
        exact Subtype.ext ((owners v).trans (congrArg iso.forward (congrArg Subtype.val same)))
      · intro same
        exact Subtype.ext (iso_injective iso ((owners v).symm.trans (congrArg Subtype.val same))))
  apply Quotient.sound
  refine ⟨⟨child.forward,child.backward,child.left_inverse,child.right_inverse,?_⟩,?_⟩
  · intro a b
    exact (election_block_tree_ENTIRE_independent_graft_CHILD_restriction first.val.fst first.val.snd root a b).symm.trans
      ((iso.edge_iff a.val b.val).trans
        (election_block_tree_ENTIRE_independent_graft_CHILD_restriction second.val.fst second.val.snd (base.forward root)
          (child.forward a) (child.forward b)))
  · exact Subtype.ext rfl

/-- A typed family of genuine rooted child graph maps at EVERY base
vertex. Equality of colors will supply these maps, without an assembly premise. -/
structure ElectionUEEMarkedGraftChildIsomorphisms {V W : Type}
    (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base) where
  child : ∀ root,GraphIso (first.val.snd.child root) (second.val.snd.child (base.forward root))
  roots : ∀ root,(child root).forward (electionBlockTreePhysicalRoot first.val.fst root)=
    electionBlockTreePhysicalRoot second.val.fst (base.forward root)

/-- Glue all independent complete fibre maps. The resulting whole map
has the specified coordinate at every original physical vertex. -/
noncomputable def electionUEEMarkedGraftGlueLabels {V W : Type}
    (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base)
    (children : ElectionUEEMarkedGraftChildIsomorphisms first second base) : LabelIso V W :=
  let indices:LabelIso _ _:=⟨base.forward,base.backward,base.left_inverse,base.right_inverse⟩
  let fibres:=fun root=>(⟨(children.child root).forward,(children.child root).backward,
    (children.child root).left_inverse,(children.child root).right_inverse⟩ :
      LabelIso (ElectionBlockTreePhysicalFibre first.val.fst root) (ElectionBlockTreePhysicalFibre second.val.fst (indices.forward root)))
  (electionUEEGraftOwnerLabels first.val.fst).trans
    ((sigmaFiberwiseLabels _ _ fibres).trans ((dependentSigmaReindexLabels indices (ElectionBlockTreePhysicalFibre second.val.fst)).trans
      (electionUEEGraftOwnerLabels second.val.fst).symm))

theorem election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_complete_CHILD_coordinate
    {V W : Type} (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base)
    (children : ElectionUEEMarkedGraftChildIsomorphisms first second base)
    (root : {v : V//first.val.fst.base v}) (a : ElectionBlockTreePhysicalFibre first.val.fst root) :
    (electionUEEMarkedGraftGlueLabels first second base children).forward a.val=((children.child root).forward a).val := by
  have coordinate:(electionUEEGraftOwnerLabels first.val.fst).forward a.val=⟨root,a⟩:=
    (electionUEEGraftOwnerLabels first.val.fst).right_inverse ⟨root,a⟩
  change ((electionUEEGraftOwnerLabels second.val.fst).backward
    ((dependentSigmaReindexLabels _ _).forward ((sigmaFiberwiseLabels _ _ _).forward
      ((electionUEEGraftOwnerLabels first.val.fst).forward a.val))))=_
  rw [coordinate]
  rfl

theorem election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_actual_BASE_root
    {V W : Type} (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base)
    (children : ElectionUEEMarkedGraftChildIsomorphisms first second base) (root : {v : V//first.val.fst.base v}) :
    (electionUEEMarkedGraftGlueLabels first second base children).forward root.val=(base.forward root).val :=
  (election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_complete_CHILD_coordinate first second base children root
    (electionBlockTreePhysicalRoot first.val.fst root)).trans (congrArg Subtype.val (children.roots root))

theorem election_UEE_ENTIRE_MARKED_graft_GLUING_preserves_AND_reflects_ENTIRE_actual_BASE_population
    {V W : Type} (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base)
    (children : ElectionUEEMarkedGraftChildIsomorphisms first second base) (v : V) :
    first.val.fst.base v↔second.val.fst.base ((electionUEEMarkedGraftGlueLabels first second base children).forward v) := by
  let labels:=electionUEEMarkedGraftGlueLabels first second base children
  have roots:=election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_actual_BASE_root first second base children
  constructor
  · intro member
    exact (roots ⟨v,member⟩).symm ▸ (base.forward ⟨v,member⟩).property
  · intro member
    let root:{w : W//second.val.fst.base w}:=⟨labels.forward v,member⟩
    have same:labels.forward (base.backward root).val=labels.forward v:=
      (roots (base.backward root)).trans (congrArg Subtype.val (base.right_inverse root))
    exact label_iso_injective labels same ▸ (base.backward root).property

/-- Both directions of the ENTIRE graph edge law: every base arc and
every original child arc is retained under the independently glued map. -/
noncomputable def electionUEEMarkedGraftGluedGraphIso {V W : Type}
    (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W)
    (base : GraphIso first.val.snd.base second.val.snd.base)
    (children : ElectionUEEMarkedGraftChildIsomorphisms first second base) :
    GraphIso (electionBlockTreePhysicalGraftGraph first.val.fst first.val.snd)
      (electionBlockTreePhysicalGraftGraph second.val.fst second.val.snd) := by
  let labels:=electionUEEMarkedGraftGlueLabels first second base children
  have coords:=election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_complete_CHILD_coordinate first second base children
  have roots:=election_UEE_ENTIRE_MARKED_graft_GLUING_retains_EVERY_actual_BASE_root first second base children
  have bases:=election_UEE_ENTIRE_MARKED_graft_GLUING_preserves_AND_reflects_ENTIRE_actual_BASE_population first second base children
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun a b=>?_⟩
  constructor
  · rintro (⟨ha,hb,edge⟩ | ⟨root,ha,hb,edge⟩)
    · have target:=(election_block_tree_ENTIRE_independent_graft_BASE_restriction second.val.fst second.val.snd
        (base.forward ⟨a,ha⟩) (base.forward ⟨b,hb⟩)).mpr ((base.edge_iff _ _).mp edge)
      rw [←roots ⟨a,ha⟩,←roots ⟨b,hb⟩] at target
      exact target
    · have target:=(election_block_tree_ENTIRE_independent_graft_CHILD_restriction second.val.fst second.val.snd
        (base.forward root) ((children.child root).forward ⟨a,ha⟩) ((children.child root).forward ⟨b,hb⟩)).mpr
        (((children.child root).edge_iff _ _).mp edge)
      rw [←coords root ⟨a,ha⟩,←coords root ⟨b,hb⟩] at target
      exact target
  · rintro (⟨ha,hb,edge⟩ | ⟨root,ha,hb,edge⟩)
    · have left:base.forward ⟨a,(bases a).mpr ha⟩=⟨labels.forward a,ha⟩:=Subtype.ext (roots _).symm
      have right:base.forward ⟨b,(bases b).mpr hb⟩=⟨labels.forward b,hb⟩:=Subtype.ext (roots _).symm
      exact Or.inl ⟨(bases a).mpr ha,(bases b).mpr hb,(base.edge_iff _ _).mpr (by rw [left,right];exact edge)⟩
    · let start:=base.backward root
      let left:ElectionBlockTreePhysicalFibre second.val.fst (base.forward start):=
        ⟨labels.forward a,ha.trans (base.right_inverse root).symm⟩
      let right:ElectionBlockTreePhysicalFibre second.val.fst (base.forward start):=
        ⟨labels.forward b,hb.trans (base.right_inverse root).symm⟩
      let x:=(children.child start).backward left
      let y:=(children.child start).backward right
      have ax:labels.forward x.val=labels.forward a:=(coords start x).trans (congrArg Subtype.val ((children.child start).right_inverse left))
      have byy:labels.forward y.val=labels.forward b:=(coords start y).trans (congrArg Subtype.val ((children.child start).right_inverse right))
      have source: electionBlockTreePhysicalGraftGraph first.val.fst first.val.snd x.val y.val:=by
        apply (election_block_tree_ENTIRE_independent_graft_CHILD_restriction first.val.fst first.val.snd start x y).mpr
        apply ((children.child start).symm.edge_iff left right).mp
        exact (election_block_tree_ENTIRE_independent_graft_CHILD_restriction second.val.fst second.val.snd
          (base.forward start) left right).mp (Or.inr ⟨root,ha,hb,edge⟩)
      rw [label_iso_injective labels ax,label_iso_injective labels byy] at source
      exact source

/-- Complete colored directed-cycle data are an exact invariant of the
WHOLE original marked graft, including every physical vertex and arc. -/
theorem election_UEE_ENTIRE_MARKED_graft_WHOLE_GRAPH_ISOMORPHISM_IFF_independent_COLORED_directed_CYCLE
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W)
    (first : ElectionUEEWholeMarkedGraftSource V) (second : ElectionUEEWholeMarkedGraftSource W) :
    (∃ iso : GraphIso (electionBlockTreePhysicalGraftGraph first.val.fst first.val.snd)
        (electionBlockTreePhysicalGraftGraph second.val.fst second.val.snd),
      ∀ v,first.val.fst.base v↔second.val.fst.base (iso.forward v))↔
    electionUEEColoredProperCycleSetoid.r (electionUEEGraftColoredCycle vertices first)
      (electionUEEGraftColoredCycle targets second) := by
  constructor
  · rintro ⟨iso,bases⟩
    exact election_UEE_ENTIRE_MARKED_graft_GRAPH_ISOMORPHISM_DERIVES_independent_COLORED_CYCLE_isomorphism vertices targets first second iso bases
  · rintro ⟨base,atoms⟩
    have pairs:∀ root,∃ iso : GraphIso (first.val.snd.child root) (second.val.snd.child (base.forward root)),
        iso.forward (electionBlockTreePhysicalRoot first.val.fst root)=electionBlockTreePhysicalRoot second.val.fst (base.forward root):=by
      intro root
      exact Quotient.exact (atoms root)
    let children:ElectionUEEMarkedGraftChildIsomorphisms first second base:=
      ⟨fun root=>Classical.choose (pairs root),fun root=>Classical.choose_spec (pairs root)⟩
    exact ⟨electionUEEMarkedGraftGluedGraphIso first second base children,
      election_UEE_ENTIRE_MARKED_graft_GLUING_preserves_AND_reflects_ENTIRE_actual_BASE_population first second base children⟩

noncomputable def electionUEEColoredProperCycleWeight (data : ElectionUEEColoredProperCycle) : Nat:=
  (data.vertices.elements.map (fun i=>electionUEERootedChildClassWeight (data.atoms i))).sum

theorem election_UEE_ENTIRE_COLORED_CYCLE_isomorphism_preserves_FULL_population
    (first second : ElectionUEEColoredProperCycle) (same : electionUEEColoredProperCycleSetoid.r first second) :
    electionUEEColoredProperCycleWeight first=electionUEEColoredProperCycleWeight second := by
  obtain ⟨iso,atoms⟩:=same
  exact weighted_sum_relabel first.vertices second.vertices
    ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ _ _
    (fun i=>congrArg electionUEERootedChildClassWeight (atoms i))

noncomputable def electionUEEColoredProperCycleClassWeight : ElectionUEEColoredProperCycleClass→Nat:=
  Quotient.lift electionUEEColoredProperCycleWeight election_UEE_ENTIRE_COLORED_CYCLE_isomorphism_preserves_FULL_population

/-- The sum of the complete child populations is exactly the whole
original stock. No separate population condition or root correction is assumed. -/
theorem election_UEE_ENTIRE_MARKED_graft_COLORED_CYCLE_weight_IS_EXACT_original_population
    {V : Type} (vertices : FiniteListing V) (source : ElectionUEEWholeMarkedGraftSource V) :
    electionUEEColoredProperCycleWeight (electionUEEGraftColoredCycle vertices source)=vertices.elements.length := by
  let fibres:=fun root=>subtypeListing vertices (fun v=>source.val.fst.owner v=root)
  have size:=bijection_listing_length vertices (sigmaListing (subtypeListing vertices source.val.fst.base) fibres)
    (electionUEEGraftOwnerLabels source.val.fst).forward (electionUEEGraftOwnerLabels source.val.fst).backward
    (electionUEEGraftOwnerLabels source.val.fst).left_inverse (electionUEEGraftOwnerLabels source.val.fst).right_inverse
  have length: (sigmaListing (subtypeListing vertices source.val.fst.base) fibres).elements.length=
    ((subtypeListing vertices source.val.fst.base).elements.map (fun root=>(fibres root).elements.length)).sum:=
      listSigma_length _ _
  exact (size.trans length).symm

/-- A genuine directed proper UEE cycle relabels on its entire stock,
with the same arcs and no new mathematical premise. -/
noncomputable def electionUEEProperCycleRelabel {I J : Type} (vertices : FiniteListing I) (targets : FiniteListing J)
    (labels : LabelIso I J) (graph : ElectionUEEOriginalCycleBlockGraph I) : ElectionUEEOriginalCycleBlockGraph J := by
  let iso:=transportedRelationIso labels graph.val
  have valid:=election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM vertices targets iso
    graph.property.1.1.1 graph.property.2
  have loopless:Loopless (transportedRelation labels graph.val):=fun v=>graph.property.1.1.1 (labels.backward v)
  refine ⟨transportedRelation labels graph.val,⟨⟨loopless,valid.1,
    election_sp_relabel_ENTIRE_robust_full iso graph.property.1.1.2.2.1,
    election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS targets valid⟩,?_⟩,valid⟩
  obtain ⟨a,b,different⟩:=graph.property.1.2
  exact ⟨labels.forward a,labels.forward b,fun same=>different (label_iso_injective labels same)⟩

noncomputable def electionUEEColoredCycleRepresentatives (data : ElectionUEEColoredProperCycle) (i : data.carrier) : ElectionUEEFiniteRootedGraph:=
  Classical.choose (Quotient.exists_rep (data.atoms i))

theorem election_UEE_ENTIRE_COLORED_CYCLE_representatives_recover_EVERY_genuine_child_CLASS
    (data : ElectionUEEColoredProperCycle) (i : data.carrier) :
    Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (electionUEEColoredCycleRepresentatives data i)=data.atoms i :=
  Classical.choose_spec (Quotient.exists_rep (data.atoms i))

abbrev ElectionUEEColoredCycleStock (data : ElectionUEEColoredProperCycle):=
  Sigma (fun i=>(electionUEEColoredCycleRepresentatives data i).carrier)

noncomputable def electionUEEColoredCycleStockListing (data : ElectionUEEColoredProperCycle) : FiniteListing (ElectionUEEColoredCycleStock data):=
  sigmaListing data.vertices (fun i=>(electionUEEColoredCycleRepresentatives data i).vertices)

noncomputable def electionUEEColoredCyclePhysicalFrame (data : ElectionUEEColoredProperCycle) :
    ElectionBlockTreePhysicalFrame (ElectionUEEColoredCycleStock data) where
  base v:=v.snd=(electionUEEColoredCycleRepresentatives data v.fst).root
  owner v:=⟨⟨v.fst,(electionUEEColoredCycleRepresentatives data v.fst).root⟩,rfl⟩
  pins b:=Subtype.ext (Sigma.ext rfl (heq_of_eq b.property.symm))

noncomputable def electionUEEColoredCycleBaseLabels (data : ElectionUEEColoredProperCycle) :
    LabelIso {v : ElectionUEEColoredCycleStock data//(electionUEEColoredCyclePhysicalFrame data).base v} data.carrier where
  forward root:=root.val.fst
  backward i:=⟨⟨i,(electionUEEColoredCycleRepresentatives data i).root⟩,rfl⟩
  left_inverse root:=Subtype.ext (Sigma.ext rfl (heq_of_eq root.property.symm))
  right_inverse _:=rfl

noncomputable def electionUEEColoredCycleFibreLabels (data : ElectionUEEColoredProperCycle)
    (root : {v : ElectionUEEColoredCycleStock data//(electionUEEColoredCyclePhysicalFrame data).base v}) :
    LabelIso (ElectionBlockTreePhysicalFibre (electionUEEColoredCyclePhysicalFrame data) root)
      (electionUEEColoredCycleRepresentatives data root.val.fst).carrier := by
  have represents:∀ a : ElectionBlockTreePhysicalFibre (electionUEEColoredCyclePhysicalFrame data) root,
      ∃ x : (electionUEEColoredCycleRepresentatives data root.val.fst).carrier,
        (⟨root.val.fst,x⟩ : ElectionUEEColoredCycleStock data)=a.val:=by
    intro a
    have tag:a.val.fst=root.val.fst:=congrArg (fun b=>b.val.fst) a.property
    have stock:∀ (v : ElectionUEEColoredCycleStock data) (i : data.carrier),v.fst=i→
        ∃ x : (electionUEEColoredCycleRepresentatives data i).carrier,(⟨i,x⟩ : ElectionUEEColoredCycleStock data)=v:=by
      intro v i same
      cases v with
      | mk j x=>cases same;exact ⟨x,rfl⟩
    exact stock a.val root.val.fst tag
  let forward:=fun a=>Classical.choose (represents a)
  have point:∀ x : (electionUEEColoredCycleRepresentatives data root.val.fst).carrier,
      (electionUEEColoredCyclePhysicalFrame data).owner ⟨root.val.fst,x⟩=root:=by
    intro x
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq root.property.symm))
  let backward:=fun x=>(⟨⟨root.val.fst,x⟩,point x⟩ : ElectionBlockTreePhysicalFibre (electionUEEColoredCyclePhysicalFrame data) root)
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    exact Subtype.ext (Classical.choose_spec (represents a))
  · intro x
    have same:=Classical.choose_spec (represents (backward x))
    have injective:∀ (a b : (electionUEEColoredCycleRepresentatives data root.val.fst).carrier),
        (⟨root.val.fst,a⟩ : ElectionUEEColoredCycleStock data)=⟨root.val.fst,b⟩→a=b:=by
      intro a b same
      cases same
      rfl
    exact injective _ x same

theorem election_UEE_ENTIRE_COLORED_CYCLE_fibre_coordinate_preserves_original_ROOT
    (data : ElectionUEEColoredProperCycle)
    (root : {v : ElectionUEEColoredCycleStock data//(electionUEEColoredCyclePhysicalFrame data).base v}) :
    (electionUEEColoredCycleFibreLabels data root).forward (electionBlockTreePhysicalRoot (electionUEEColoredCyclePhysicalFrame data) root)=
      (electionUEEColoredCycleRepresentatives data root.val.fst).root := by
  have inverse: (electionUEEColoredCycleFibreLabels data root).backward (electionUEEColoredCycleRepresentatives data root.val.fst).root=
      electionBlockTreePhysicalRoot (electionUEEColoredCyclePhysicalFrame data) root:=by
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq root.property.symm))
  exact (congrArg (electionUEEColoredCycleFibreLabels data root).forward inverse).symm.trans
    ((electionUEEColoredCycleFibreLabels data root).right_inverse _)

noncomputable def electionUEEColoredCyclePhysicalChildren (data : ElectionUEEColoredProperCycle) :
    ElectionUEEIndependentPhysicalChildren (electionUEEColoredCyclePhysicalFrame data) := by
  intro root
  let original:=electionUEEColoredCycleRepresentatives data root.val.fst
  let labels:=electionUEEColoredCycleFibreLabels data root
  let iso:=transportedRelationIso labels.symm original.graph
  refine ⟨transportedRelation labels.symm original.graph,(fun v=>original.loopless (labels.forward v)),?_⟩
  exact election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM original.vertices
    (subtypeListing (electionUEEColoredCycleStockListing data) (fun v=>(electionUEEColoredCyclePhysicalFrame data).owner v=root))
    iso original.loopless original.uee

/-- Assemble EVERY independent colored cycle on the disjoint complete
stocks of its independently chosen genuine rooted graph representatives. -/
noncomputable def electionUEEColoredCycleGraft (data : ElectionUEEColoredProperCycle) :
    ElectionUEEWholeMarkedGraftSource (ElectionUEEColoredCycleStock data) := by
  let frame:=electionUEEColoredCyclePhysicalFrame data
  let vertices:=electionUEEColoredCycleStockListing data
  let base:=electionUEEProperCycleRelabel data.vertices (subtypeListing vertices frame.base)
    (electionUEEColoredCycleBaseLabels data).symm data.cycle
  let children:=electionUEEColoredCyclePhysicalChildren data
  exact ⟨⟨frame,{
    base:=base.val
    baseOriginal:=base.property.1
    child:=fun root=>(children root).val
    childLoopless:=fun root=>(children root).property.1
    childStrong:=fun root=>(children root).property.2.1
    childValid:=fun root=>election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS
      (subtypeListing vertices (fun v=>frame.owner v=root)) (children root).property.2}⟩,
    base.property.2,fun root=>(children root).property.2⟩

/-- EVERY color, the actual directed base, and all physical child
populations are recovered after the independent realization. -/
theorem election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_realization_recovers_ENTIRE_cycle_CLASS
    (data : ElectionUEEColoredProperCycle) :
    electionUEEColoredProperCycleSetoid.r
      (electionUEEGraftColoredCycle (electionUEEColoredCycleStockListing data) (electionUEEColoredCycleGraft data)) data := by
  let labels:=electionUEEColoredCycleBaseLabels data
  refine ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun _ _=>Iff.rfl⟩,fun root=>?_⟩
  have original:Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid
      (electionUEEGraftChildData (electionUEEColoredCycleStockListing data) (electionUEEColoredCycleGraft data) root)=
        Quotient.mk electionUEEFiniteRootedGraphIsomorphismSetoid (electionUEEColoredCycleRepresentatives data root.val.fst):=by
    apply Quotient.sound
    let fibre:=electionUEEColoredCycleFibreLabels data root
    exact ⟨⟨fibre.forward,fibre.backward,fibre.left_inverse,fibre.right_inverse,fun _ _=>Iff.rfl⟩,
      election_UEE_ENTIRE_COLORED_CYCLE_fibre_coordinate_preserves_original_ROOT data root⟩
  exact original.trans (election_UEE_ENTIRE_COLORED_CYCLE_representatives_recover_EVERY_genuine_child_CLASS data root.val.fst)

theorem election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_realization_HAS_EXACT_full_population
    (data : ElectionUEEColoredProperCycle) :
    (electionUEEColoredCycleStockListing data).elements.length=electionUEEColoredProperCycleWeight data := by
  exact (election_UEE_ENTIRE_MARKED_graft_COLORED_CYCLE_weight_IS_EXACT_original_population
    (electionUEEColoredCycleStockListing data) (electionUEEColoredCycleGraft data)).symm.trans
      (election_UEE_ENTIRE_COLORED_CYCLE_isomorphism_preserves_FULL_population _ _
        (election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_realization_recovers_ENTIRE_cycle_CLASS data))

/-- Extract only from the original graph and its actual maximal marked
block; the established whole graft inverse supplies the complete owner fibres. -/
noncomputable def electionUEEOriginalBlockColoredCycle {V : Type} (vertices : FiniteListing V)
    (graph : ElectionUEEOriginalBlockMarkedGraph V) : ElectionUEEColoredProperCycle:=
  electionUEEGraftColoredCycle vertices ((electionUEEDirectOriginalMarkedGraftLabels vertices).backward graph)

theorem election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_ISOMORPHISM_IFF_independent_COLORED_CYCLE_isomorphism
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W)
    (first : ElectionUEEOriginalBlockMarkedGraph V) (second : ElectionUEEOriginalBlockMarkedGraph W) :
    (∃ iso : GraphIso first.fst.val second.fst.val,∀ v,first.snd.val v↔second.snd.val (iso.forward v))↔
    electionUEEColoredProperCycleSetoid.r (electionUEEOriginalBlockColoredCycle vertices first)
      (electionUEEOriginalBlockColoredCycle targets second) := by
  let left:=(electionUEEDirectOriginalMarkedGraftLabels vertices).backward first
  let right:=(electionUEEDirectOriginalMarkedGraftLabels targets).backward second
  have leftGraph:electionBlockTreePhysicalGraftGraph left.val.fst left.val.snd=first.fst.val:=
    congrArg (fun g : ElectionUEEOriginalBlockMarkedGraph V=>g.fst.val)
      ((electionUEEDirectOriginalMarkedGraftLabels vertices).right_inverse first)
  have rightGraph:electionBlockTreePhysicalGraftGraph right.val.fst right.val.snd=second.fst.val:=
    congrArg (fun g : ElectionUEEOriginalBlockMarkedGraph W=>g.fst.val)
      ((electionUEEDirectOriginalMarkedGraftLabels targets).right_inverse second)
  have leftBase:left.val.fst.base=first.snd.val:=rfl
  have rightBase:right.val.fst.base=second.snd.val:=rfl
  have bridge:=election_UEE_ENTIRE_MARKED_graft_WHOLE_GRAPH_ISOMORPHISM_IFF_independent_COLORED_directed_CYCLE vertices targets left right
  rw [leftGraph,rightGraph,leftBase,rightBase] at bridge
  exact bridge

theorem election_UEE_ENTIRE_original_PROPER_BLOCK_colored_cycle_HAS_EXACT_full_original_population
    {V : Type} (vertices : FiniteListing V) (graph : ElectionUEEOriginalBlockMarkedGraph V) :
    electionUEEColoredProperCycleWeight (electionUEEOriginalBlockColoredCycle vertices graph)=vertices.elements.length:=
  election_UEE_ENTIRE_MARKED_graft_COLORED_CYCLE_weight_IS_EXACT_original_population vertices _

noncomputable def electionUEEOriginalBlockColoredCycleCode {V : Type} (vertices : FiniteListing V) :
    Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices)→
      {cycle : ElectionUEEColoredProperCycleClass//electionUEEColoredProperCycleClassWeight cycle=vertices.elements.length}:=
  Quotient.lift (fun graph=>⟨Quotient.mk _ (electionUEEOriginalBlockColoredCycle vertices graph),
    election_UEE_ENTIRE_original_PROPER_BLOCK_colored_cycle_HAS_EXACT_full_original_population vertices graph⟩) (by
      intro first second same
      apply Subtype.ext
      apply Quotient.sound
      exact (election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_ISOMORPHISM_IFF_independent_COLORED_CYCLE_isomorphism vertices vertices first second).mp same)

theorem election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_INJECTIVE
    {V : Type} (vertices : FiniteListing V)
    (first second : Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices))
    (same : electionUEEOriginalBlockColoredCycleCode vertices first=electionUEEOriginalBlockColoredCycleCode vertices second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      exact (election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_ISOMORPHISM_IFF_independent_COLORED_CYCLE_isomorphism vertices vertices first second).mpr
        (Quotient.exact (congrArg Subtype.val same))

/-- Relabel the direct original marked graph between arbitrary finite
physical stocks, preserving all directed arcs and actual block membership. -/
noncomputable def electionUEEOriginalBlockAcrossStock {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W)
    (labels : LabelIso V W) (graph : ElectionUEEOriginalBlockMarkedGraph V) : ElectionUEEOriginalBlockMarkedGraph W:=
  ⟨⟨transportedRelation labels graph.fst.val,(fun v=>graph.fst.property.1 (labels.backward v)),
    election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM vertices targets
      (transportedRelationIso labels graph.fst.val) graph.fst.property.1 graph.fst.property.2⟩,
    ⟨(fun v=>graph.snd.val (labels.backward v)),
      election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport (transportedRelationIso labels graph.fst.val) graph.snd.property.1,by
        obtain ⟨a,b,ha,hb,different⟩:=graph.snd.property.2
        exact ⟨labels.forward a,labels.forward b,by simpa only [labels.left_inverse] using ha,
          by simpa only [labels.left_inverse] using hb,fun same=>different (label_iso_injective labels same)⟩⟩⟩

/-- EVERY independent colored cycle of the exact total weight is realized
on the SAME original physical stock; there is no realizability condition in
the independent class domain. -/
theorem election_UEE_ENTIRE_EVERY_weight_valid_COLORED_CYCLE_realized_ON_SAME_original_PROPER_BLOCK_stock
    {V : Type} (vertices : FiniteListing V) (data : ElectionUEEColoredProperCycle)
    (population : electionUEEColoredProperCycleWeight data=vertices.elements.length) :
    ∃ graph : ElectionUEEOriginalBlockMarkedGraph V,
      Quotient.mk electionUEEColoredProperCycleSetoid (electionUEEOriginalBlockColoredCycle vertices graph)=Quotient.mk _ data := by
  let stock:=electionUEEColoredCycleStockListing data
  let source:=electionUEEColoredCycleGraft data
  let original:=(electionUEEDirectOriginalMarkedGraftLabels stock).forward source
  have size:stock.elements.length=vertices.elements.length:=
    (election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_realization_HAS_EXACT_full_population data).trans population
  let labels:=equalSizeLabelIso stock vertices size
  let target:=electionUEEOriginalBlockAcrossStock stock vertices labels original
  have recovers:Quotient.mk electionUEEColoredProperCycleSetoid (electionUEEOriginalBlockColoredCycle stock original)=Quotient.mk _ data:=by
    change Quotient.mk _ (electionUEEGraftColoredCycle stock
      ((electionUEEDirectOriginalMarkedGraftLabels stock).backward ((electionUEEDirectOriginalMarkedGraftLabels stock).forward source)))=_
    rw [(electionUEEDirectOriginalMarkedGraftLabels stock).left_inverse]
    exact Quotient.sound (election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_realization_recovers_ENTIRE_cycle_CLASS data)
  have moved:Quotient.mk electionUEEColoredProperCycleSetoid (electionUEEOriginalBlockColoredCycle stock original)=
      Quotient.mk _ (electionUEEOriginalBlockColoredCycle vertices target):=by
    apply Quotient.sound
    apply (election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_ISOMORPHISM_IFF_independent_COLORED_CYCLE_isomorphism stock vertices original target).mp
    refine ⟨transportedRelationIso labels original.fst.val,fun v=>?_⟩
    change original.snd.val v↔original.snd.val (labels.backward (labels.forward v))
    rw [labels.left_inverse]
  exact ⟨target,moved.symm.trans recovers⟩

theorem election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_SURJECTIVE
    {V : Type} (vertices : FiniteListing V)
    (cycle : {cycle : ElectionUEEColoredProperCycleClass//electionUEEColoredProperCycleClassWeight cycle=vertices.elements.length}) :
    ∃ graph : Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices),
      electionUEEOriginalBlockColoredCycleCode vertices graph=cycle := by
  rcases cycle with ⟨cycle,population⟩
  induction cycle using Quotient.inductionOn with
  | h data=>
    obtain ⟨graph,same⟩:=election_UEE_ENTIRE_EVERY_weight_valid_COLORED_CYCLE_realized_ON_SAME_original_PROPER_BLOCK_stock vertices data population
    exact ⟨Quotient.mk _ graph,Subtype.ext same⟩

/-- BOTH ENTIRE original proper-block-marked graph-class/ALL independent
colored directed-cycle-class maps and inverses, at every exact original
population. No image restriction or graph grammar is assumed. -/
noncomputable def electionUEEOriginalProperBlockColoredCycleClassLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices))
      {cycle : ElectionUEEColoredProperCycleClass//electionUEEColoredProperCycleClassWeight cycle=vertices.elements.length} where
  forward:=electionUEEOriginalBlockColoredCycleCode vertices
  backward cycle:=Classical.choose (election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_SURJECTIVE vertices cycle)
  left_inverse graph:=election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_INJECTIVE vertices _ graph
    (Classical.choose_spec (election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_SURJECTIVE vertices
      (electionUEEOriginalBlockColoredCycleCode vertices graph)))
  right_inverse cycle:=Classical.choose_spec (election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_colored_cycle_CODE_IS_SURJECTIVE vertices cycle)

noncomputable def electionUEEColoredProperCycleClassListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing {cycle : ElectionUEEColoredProperCycleClass//electionUEEColoredProperCycleClassWeight cycle=vertices.elements.length}:=
  let original:=quotientListing (electionUEEOriginalBlockMarkedGraphListing vertices) (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices)
  let labels:=electionUEEOriginalProperBlockColoredCycleClassLabels vertices
  listingFromCover (original.elements.map labels.forward) (fun cycle=>List.mem_map.mpr
    ⟨labels.backward cycle,original.complete _,labels.right_inverse cycle⟩)

theorem election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_ALL_independent_COLORED_CYCLE_CLASS_count
    {V : Type} (vertices : FiniteListing V) :
    electionUEEOriginalBlockMarkedClassNumber vertices=finiteCardinality ⟨electionUEEColoredProperCycleClassListing vertices⟩ := by
  let labels:=electionUEEOriginalProperBlockColoredCycleClassLabels vertices
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end
section
open Classical

/-- The canonical directed cycle advances one position in the given
orientation. Only its cyclic order, not a root or reflection, is retained. -/
def electionUEECanonicalCycleRelation (n : Nat) (positive : 0<n) (a b : Fin n) : Prop:=
  (cyclicPermutation n positive).forward a=b

theorem election_UEE_ENTIRE_canonical_CYCLE_is_STRONG (n : Nat) (positive : 0<n) :
    Strong (electionUEECanonicalCycleRelation n positive) := by
  intro a b
  have allSteps:∀ steps,Reach (electionUEECanonicalCycleRelation n positive) a (((cyclicPermutation n positive).power steps).forward a):=by
    intro steps
    induction steps with
    | zero=>exact Reach.refl
    | succ k ih=>exact Reach.tail ih rfl
  obtain ⟨steps,same⟩:=cyclic_power_between n positive a b
  exact same ▸ allSteps steps

noncomputable def electionUEECanonicalProperCycle (n : Nat) (size : 2≤n) : ElectionUEEOriginalCycleBlockGraph (Fin n) := by
  have positive:0<n:=by omega
  let permutation:=cyclicPermutation n positive
  let E:=electionUEECanonicalCycleRelation n positive
  have loopless:Loopless E:=by
    intro v edge
    exact cyclic_power_no_earlier_return n positive v 1 (by omega) (by omega) edge
  have strong:Strong E:=election_UEE_ENTIRE_canonical_CYCLE_is_STRONG n positive
  let selected:SelectedStrongGraph (Fin n) (fun _=>True):=⟨E,loopless,strong,fun v _=>by
    refine ⟨permutation.backward v,permutation.right_inverse v,?_,?_⟩
    · intro same
      apply loopless v
      change permutation.forward v=v
      simpa only [same] using permutation.right_inverse v
    · intro q other
      exact Or.inl (label_iso_injective permutation (other.trans (permutation.right_inverse v).symm))⟩
  let root:Fin n:=⟨0,positive⟩
  exact (electionUEEOriginalCycleSelectedGraphLabels (finListing n) (by simpa only [fin_listing_length] using size) root).backward
    ⟨selected,root,full_predecessor_every_header (finListing n) loopless strong (graphPredecessors selected) root⟩

/-- The actual unique successor permutation is recovered from the
original directed base graph; strongness supplies every successor/predecessor. -/
noncomputable def electionUEEActualCycleSuccessor (data : ElectionUEEColoredProperCycle) : LabelIso data.carrier data.carrier := by
  have size:2≤data.vertices.elements.length:=
    (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count data.vertices).mp data.cycle.property.1.2
  have next:=fun v=>finite_strong_outgoing data.vertices size data.cycle.property.2.1 v
  have prev:=fun v=>finite_strong_outgoing data.vertices size (strong_reverse.mp data.cycle.property.2.1) v
  have outgoing:=election_UEE_ENTIRE_original_ROBUST_support_FORCES_ALL_successors_unique
    data.cycle.property.2 data.cycle.property.1.1.1 data.cycle.property.1.1.2.2.1
  have incoming:=election_UEE_ENTIRE_finite_STRONG_functional_GRAPH_ALL_predecessors_unique data.vertices size
    data.cycle.property.2.1 data.cycle.property.1.1.1 outgoing
  exact {
    forward:=fun v=>Classical.choose (next v)
    backward:=fun v=>Classical.choose (prev v)
    left_inverse:=fun v=>incoming _ _ _ (Classical.choose_spec (prev (Classical.choose (next v)))) (Classical.choose_spec (next v))
    right_inverse:=fun v=>outgoing _ _ _ (Classical.choose_spec (next (Classical.choose (prev v)))) (Classical.choose_spec (prev v))}

theorem election_UEE_ENTIRE_actual_CYCLE_arcs_ARE_EXACT_successor_permutation
    (data : ElectionUEEColoredProperCycle) (a b : data.carrier) :
    data.cycle.val a b↔(electionUEEActualCycleSuccessor data).forward a=b := by
  have size:2≤data.vertices.elements.length:=
    (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count data.vertices).mp data.cycle.property.1.2
  have next:=fun v=>finite_strong_outgoing data.vertices size data.cycle.property.2.1 v
  have outgoing:=election_UEE_ENTIRE_original_ROBUST_support_FORCES_ALL_successors_unique
    data.cycle.property.2 data.cycle.property.1.1.1 data.cycle.property.1.1.2.2.1
  change data.cycle.val a b↔Classical.choose (next a)=b
  exact ⟨fun edge=>outgoing _ _ _ (Classical.choose_spec (next a)) edge,
    fun same=>same ▸ Classical.choose_spec (next a)⟩

theorem election_UEE_ENTIRE_actual_CYCLE_successor_has_ONE_full_original_ORBIT
    (data : ElectionUEEColoredProperCycle) (root v : data.carrier) :
    SamePermutationOrbit (electionUEEActualCycleSuccessor data) root v := by
  have path:=data.cycle.property.2.1 root v
  induction path with
  | refl=>exact same_permutation_orbit_refl _ _
  | @tail a b path edge ih=>
    have step:SamePermutationOrbit (electionUEEActualCycleSuccessor data) a b:=by
      have same:=(election_UEE_ENTIRE_actual_CYCLE_arcs_ARE_EXACT_successor_permutation data a b).mp edge
      exact same ▸ label_power_in_orbit (electionUEEActualCycleSuccessor data) 1 a
    exact same_permutation_orbit_trans ih step

theorem election_UEE_ENTIRE_actual_directed_CYCLE_HAS_complete_canonical_CYCLIC_coordinates
    (data : ElectionUEEColoredProperCycle) :
    ∃ iso : GraphIso (electionUEECanonicalCycleRelation data.vertices.elements.length
        (by obtain ⟨a,b,different⟩:=data.cycle.property.1.2;exact finite_listing_positive data.vertices a)) data.cycle.val,True := by
  obtain ⟨root,other,different⟩:=data.cycle.property.1.2
  let n:=data.vertices.elements.length
  have positive:0<n:=finite_listing_positive data.vertices root
  let source:=cyclicPermutation n positive
  let target:=electionUEEActualCycleSuccessor data
  have same:PermutationOrbitInventory (finListing n) source=PermutationOrbitInventory data.vertices target:=by
    funext k
    rw [transitive_permutation_inventory (finListing n) source ⟨0,positive⟩ (fun v=>cyclic_single_orbit n positive _ v) k,
      transitive_permutation_inventory data.vertices target root (fun v=>election_UEE_ENTIRE_actual_CYCLE_successor_has_ONE_full_original_ORBIT data root v) k,
      cardinality_from_listing _ (finListing n),cardinality_from_listing _ data.vertices,fin_listing_length]
  let labels:=actualCycleInventoryConjugacy (finListing n) data.vertices source target same
  have commutes:=actual_cycle_inventory_conjugacy_commutes (finListing n) data.vertices source target same
  refine ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun a b=>?_⟩,True.intro⟩
  rw [election_UEE_ENTIRE_actual_CYCLE_arcs_ARE_EXACT_successor_permutation]
  change source.forward a=b↔target.forward (labels.forward a)=labels.forward b
  rw [←commutes]
  exact ⟨congrArg labels.forward,fun eq=>label_iso_injective labels eq⟩

/-- Every isomorphism of canonical directed cycles is an actual rotation,
with the phase determined by the image of position zero. -/
theorem election_UEE_ENTIRE_canonical_directed_CYCLE_ISOMORPHISM_IS_literal_ROTATION
    (n : Nat) (positive : 0<n)
    (iso : GraphIso (electionUEECanonicalCycleRelation n positive) (electionUEECanonicalCycleRelation n positive)) :
    ∃ phase : Fin n,∀ i,iso.forward i=(cyclicPhaseLabels n positive phase).forward i := by
  let labels:LabelIso (Fin n) (Fin n):=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  have commutes:∀ i,labels.forward ((cyclicPermutation n positive).forward i)=
      (cyclicPermutation n positive).forward (labels.forward i):=by
    intro i
    exact ((iso.edge_iff i ((cyclicPermutation n positive).forward i)).mp rfl).symm
  let origin:Fin n:=⟨0,positive⟩
  refine ⟨iso.forward origin,fun i=>?_⟩
  have originPower:((cyclicPermutation n positive).power i.val).forward origin=i:=by
    apply Fin.ext
    rw [cyclic_power_value]
    change (0+i.val)%n=i.val
    simpa only [Nat.zero_add] using Nat.mod_eq_of_lt i.isLt
  have point:=equivariant_labels_power labels (cyclicPermutation n positive) (cyclicPermutation n positive) commutes i.val origin
  rw [originPower] at point
  apply Fin.ext
  have values:=congrArg Fin.val point
  rw [cyclic_power_value] at values
  exact values.trans (congrArg (fun x=>x%n) (Nat.add_comm (iso.forward origin).val i.val))

def electionUEECanonicalCycleRotationIso (n : Nat) (positive : 0<n) (phase : Fin n) :
    GraphIso (electionUEECanonicalCycleRelation n positive) (electionUEECanonicalCycleRelation n positive) := by
  let labels:=cyclicPhaseLabels n positive phase
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun a b=>?_⟩
  change (cyclicPermutation n positive).forward a=b↔(cyclicPermutation n positive).forward (labels.forward a)=labels.forward b
  rw [←cyclic_phase_labels_commutes n positive phase]
  exact ⟨congrArg labels.forward,fun same=>label_iso_injective labels same⟩

structure ElectionUEERootedProperCyclicWord : Type 1 where
  length : Nat
  proper : 2≤length
  letters : Fin length→ElectionUEERootedChildClass

noncomputable def electionUEERootedProperWordColoredCycle (word : ElectionUEERootedProperCyclicWord) : ElectionUEEColoredProperCycle where
  carrier:=Fin word.length
  vertices:=finListing word.length
  cycle:=electionUEECanonicalProperCycle word.length word.proper
  atoms:=word.letters

/-- The independent word relation is ONLY a rotation of its supplied
letters. It contains no original assembled graph or graph-class image test. -/
def ElectionUEERootedProperWordRotation (first second : ElectionUEERootedProperCyclicWord) : Prop:=
  ∃ same : first.length=second.length,∃ phase : Fin first.length,
    ∀ i,first.letters i=second.letters (Fin.cast same ((cyclicPhaseLabels first.length (by have h:=first.proper;omega) phase).forward i))

theorem election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION
    (first second : ElectionUEERootedProperCyclicWord) :
    electionUEEColoredProperCycleSetoid.r (electionUEERootedProperWordColoredCycle first)
      (electionUEERootedProperWordColoredCycle second)↔ElectionUEERootedProperWordRotation first second := by
  cases first with
  | mk n size letters=>
    cases second with
    | mk m otherSize otherLetters=>
      have lengthOfIso:∀ iso : GraphIso (electionUEECanonicalCycleRelation n (by omega))
          (electionUEECanonicalCycleRelation m (by omega)),n=m:=by
        intro iso
        have count:=bijection_listing_length (finListing n) (finListing m) iso.forward iso.backward iso.left_inverse iso.right_inverse
        simpa only [fin_listing_length] using count
      constructor
      · rintro ⟨iso,atoms⟩
        have same:=lengthOfIso iso
        cases same
        obtain ⟨phase,points⟩:=election_UEE_ENTIRE_canonical_directed_CYCLE_ISOMORPHISM_IS_literal_ROTATION n (by omega) iso
        refine ⟨rfl,phase,fun i=>?_⟩
        exact (atoms i).trans (congrArg otherLetters (points i))
      · rintro ⟨same,phase,atoms⟩
        cases same
        exact ⟨electionUEECanonicalCycleRotationIso n (by omega) phase,atoms⟩

def electionUEERootedProperCyclicWordSetoid : Setoid ElectionUEERootedProperCyclicWord where
  r:=ElectionUEERootedProperWordRotation
  iseqv:=⟨(by
      intro word
      exact (election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION word word).mp
        (electionUEEColoredProperCycleSetoid.refl _)),
    (by
      intro first second same
      exact (election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION second first).mp
        (electionUEEColoredProperCycleSetoid.symm ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first second).mpr same))),
    (by
      intro first second third left right
      exact (election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first third).mp
        (electionUEEColoredProperCycleSetoid.trans
          ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first second).mpr left)
          ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION second third).mpr right)))⟩

abbrev ElectionUEERootedProperCyclicWordClass:=Quotient electionUEERootedProperCyclicWordSetoid

/-- The word-to-cycle map is defined on ALL independently supplied
words; the proved rotation criterion supplies representative independence. -/
noncomputable def electionUEEProperCyclicWordColoredCycleClassCode :
    ElectionUEERootedProperCyclicWordClass→ElectionUEEColoredProperCycleClass:=
  Quotient.lift (fun word=>Quotient.mk _ (electionUEERootedProperWordColoredCycle word)) (by
    intro first second same
    exact Quotient.sound ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first second).mpr same))

theorem election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_INJECTIVE
    (first second : ElectionUEERootedProperCyclicWordClass)
    (same : electionUEEProperCyclicWordColoredCycleClassCode first=electionUEEProperCyclicWordColoredCycleClassCode second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      exact Quotient.sound ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first second).mp
        (Quotient.exact same))

/-- Every independent colored directed cycle admits its ENTIRE word of
genuine rooted child classes in the actual forward orientation. -/
theorem election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_HAS_genuine_complete_WORD_realization
    (data : ElectionUEEColoredProperCycle) :
    ∃ word : ElectionUEERootedProperCyclicWord,
      electionUEEColoredProperCycleSetoid.r (electionUEERootedProperWordColoredCycle word) data := by
  obtain ⟨iso,_⟩:=election_UEE_ENTIRE_actual_directed_CYCLE_HAS_complete_canonical_CYCLIC_coordinates data
  have size:2≤data.vertices.elements.length:=
    (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count data.vertices).mp data.cycle.property.1.2
  exact ⟨⟨data.vertices.elements.length,size,fun i=>data.atoms (iso.forward i)⟩,iso,fun _=>rfl⟩

theorem election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_SURJECTIVE
    (cycle : ElectionUEEColoredProperCycleClass) :
    ∃ word : ElectionUEERootedProperCyclicWordClass,electionUEEProperCyclicWordColoredCycleClassCode word=cycle := by
  induction cycle using Quotient.inductionOn with
  | h data=>
    obtain ⟨word,same⟩:=election_UEE_ENTIRE_EVERY_independent_COLORED_CYCLE_HAS_genuine_complete_WORD_realization data
    exact ⟨Quotient.mk _ word,Quotient.sound same⟩

/-- BOTH ALL independent colored directed-cycle-class/ALL actual child
word-rotation-class maps and inverses. No reflection or realization filter
is inserted into either class domain. -/
noncomputable def electionUEEProperCyclicWordColoredCycleClassLabels :
    LabelIso ElectionUEERootedProperCyclicWordClass ElectionUEEColoredProperCycleClass where
  forward:=electionUEEProperCyclicWordColoredCycleClassCode
  backward cycle:=Classical.choose (election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_SURJECTIVE cycle)
  left_inverse word:=election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_INJECTIVE _ word
    (Classical.choose_spec (election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_SURJECTIVE
      (electionUEEProperCyclicWordColoredCycleClassCode word)))
  right_inverse cycle:=Classical.choose_spec (election_UEE_ENTIRE_proper_CYCLIC_WORD_CLASS_cycle_CODE_IS_SURJECTIVE cycle)

noncomputable def electionUEERootedProperCyclicWordWeight (word : ElectionUEERootedProperCyclicWord) : Nat:=
  ((finListing word.length).elements.map (fun i=>electionUEERootedChildClassWeight (word.letters i))).sum

theorem election_UEE_ENTIRE_literal_WORD_rotation_preserves_EXACT_genuine_CHILD_population
    (first second : ElectionUEERootedProperCyclicWord) (same : ElectionUEERootedProperWordRotation first second) :
    electionUEERootedProperCyclicWordWeight first=electionUEERootedProperCyclicWordWeight second :=
  election_UEE_ENTIRE_COLORED_CYCLE_isomorphism_preserves_FULL_population _ _
    ((election_UEE_ENTIRE_independent_COLORED_directed_WORD_CYCLES_are_ISOMORPHIC_IFF_literal_WORD_ROTATION first second).mpr same)

noncomputable def electionUEERootedProperCyclicWordClassWeight : ElectionUEERootedProperCyclicWordClass→Nat:=
  Quotient.lift electionUEERootedProperCyclicWordWeight election_UEE_ENTIRE_literal_WORD_rotation_preserves_EXACT_genuine_CHILD_population

theorem election_UEE_ENTIRE_cyclic_WORD_CLASS_cycle_BOTH_maps_preserve_EXACT_total_weight
    (word : ElectionUEERootedProperCyclicWordClass) :
    electionUEERootedProperCyclicWordClassWeight word=
      electionUEEColoredProperCycleClassWeight (electionUEEProperCyclicWordColoredCycleClassLabels.forward word) := by
  induction word using Quotient.inductionOn with
  | h word=>rfl

noncomputable def electionUEEProperCyclicWordWeightClassLabels (n : Nat) :
    LabelIso {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=n}
      {cycle : ElectionUEEColoredProperCycleClass//electionUEEColoredProperCycleClassWeight cycle=n}:=
  restrictedLabelIso electionUEEProperCyclicWordColoredCycleClassLabels _ _ (fun word=>
    Iff.of_eq (congrArg (fun w=>w=n) (election_UEE_ENTIRE_cyclic_WORD_CLASS_cycle_BOTH_maps_preserve_EXACT_total_weight word)))

/-- BOTH complete original proper-block-marked graph-class/ALL genuine
rooted-child cyclic-word rotation-class maps and inverses on EVERY original
physical stock, with exactly the full original population. -/
noncomputable def electionUEEOriginalProperBlockCyclicWordClassLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices))
      {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=vertices.elements.length}:=
  (electionUEEOriginalProperBlockColoredCycleClassLabels vertices).trans
    (electionUEEProperCyclicWordWeightClassLabels vertices.elements.length).symm

noncomputable def electionUEEProperCyclicWordClassListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=vertices.elements.length}:=
  let cycles:=electionUEEColoredProperCycleClassListing vertices
  let labels:=(electionUEEProperCyclicWordWeightClassLabels vertices.elements.length).symm
  listingFromCover (cycles.elements.map labels.forward) (fun word=>List.mem_map.mpr
    ⟨labels.backward word,cycles.complete _,labels.right_inverse word⟩)

theorem election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_ALL_genuine_CHILD_CYCLIC_WORD_ROTATION_CLASS_count
    {V : Type} (vertices : FiniteListing V) :
    electionUEEOriginalBlockMarkedClassNumber vertices=finiteCardinality ⟨electionUEEProperCyclicWordClassListing vertices⟩ := by
  let labels:=electionUEEOriginalProperBlockCyclicWordClassLabels vertices
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_UEE_ENTIRE_original_PROPER_BLOCK_CLASS_and_ALL_genuine_weight_valid_CYCLIC_WORD_CLASSES_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) :
    (∀ graph,(electionUEEOriginalProperBlockCyclicWordClassLabels vertices).backward
      ((electionUEEOriginalProperBlockCyclicWordClassLabels vertices).forward graph)=graph) ∧
    (∀ word,(electionUEEOriginalProperBlockCyclicWordClassLabels vertices).forward
      ((electionUEEOriginalProperBlockCyclicWordClassLabels vertices).backward word)=word):=
  ⟨(electionUEEOriginalProperBlockCyclicWordClassLabels vertices).left_inverse,
    (electionUEEOriginalProperBlockCyclicWordClassLabels vertices).right_inverse⟩

noncomputable def electionUEERootedProperCyclicWordClassLength : ElectionUEERootedProperCyclicWordClass→Nat:=
  Quotient.lift ElectionUEERootedProperCyclicWord.length (fun _ _ same=>same.choose)

/-- Every letter is a nonempty original rooted graph. Thus all length
groupings used in the CYC count are finite and bounded by actual population. -/
theorem election_UEE_ENTIRE_genuine_CYCLIC_WORD_length_IS_BOUNDED_BY_total_original_population
    (word : ElectionUEERootedProperCyclicWord) : word.length≤electionUEERootedProperCyclicWordWeight word := by
  have bound:∀ xs : List (Fin word.length),xs.length≤
      (xs.map (fun i=>electionUEERootedChildClassWeight (word.letters i))).sum:=by
    intro xs
    induction xs with
    | nil=>exact Nat.le_refl 0
    | cons i rest ih=>
      have positive:=election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE (word.letters i)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have all:=bound (finListing word.length).elements
  rw [fin_listing_length] at all
  exact all

theorem election_UEE_ENTIRE_EVERY_genuine_CYCLIC_WORD_CLASS_HAS_length_AT_LEAST_TWO_and_BOUNDED_BY_full_population
    (word : ElectionUEERootedProperCyclicWordClass) :
    2≤electionUEERootedProperCyclicWordClassLength word ∧
      electionUEERootedProperCyclicWordClassLength word≤electionUEERootedProperCyclicWordClassWeight word := by
  induction word using Quotient.inductionOn with
  | h word=>exact ⟨word.proper,election_UEE_ENTIRE_genuine_CYCLIC_WORD_length_IS_BOUNDED_BY_total_original_population word⟩

/-- In particular the original proper-block term has no zero- or
one-vertex contribution. The singleton B term in CYC is therefore a
separate correction, rather than a spurious original proper block. -/
theorem election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_CLASS_count_BELOW_TWO_vertices_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (small : vertices.elements.length<2) :
    electionUEEOriginalBlockMarkedClassNumber vertices=0 := by
  unfold electionUEEOriginalBlockMarkedClassNumber
  apply cardinality_empty
  intro graph
  let word:=(electionUEEOriginalProperBlockCyclicWordClassLabels vertices).forward graph
  have bounds:=election_UEE_ENTIRE_EVERY_genuine_CYCLIC_WORD_CLASS_HAS_length_AT_LEAST_TWO_and_BOUNDED_BY_full_population word.val
  have weight:=word.property
  omega

end
section
open Classical
universe w

/-- Literal invariant functions, with values in an arbitrary independent
alphabet. No assembled graph, grammar or coefficient is stored. -/
abbrev ElectionUEEInvariantSlotFunctions {V : Type} (permutation : LabelIso V V) (A : Type w):=
  {letters : V→A//∀ v,letters (permutation.forward v)=letters v}

theorem election_UEE_ENTIRE_invariant_SLOT_function_IS_CONSTANT_ON_EVERY_actual_ORBIT
    {V : Type} {A : Type w} (permutation : LabelIso V V)
    (letters : ElectionUEEInvariantSlotFunctions permutation A) {a b : V}
    (same : SamePermutationOrbit permutation a b) : letters.val a=letters.val b := by
  induction same with
  | refl=>rfl
  | @tail x y _ edge ih=>
    apply ih.trans
    rcases edge with forward | backward
    · exact (letters.property x).symm.trans (congrArg letters.val forward.symm)
    · exact (congrArg letters.val backward).trans (letters.property y)

/-- BOTH invariant full-word/ALL independent orbit-letter function maps.
All slot coordinates are retained by the two inverse identities. -/
def electionUEEInvariantSlotOrbitFunctionLabels {V : Type} (permutation : LabelIso V V) (A : Type w) :
    LabelIso (ElectionUEEInvariantSlotFunctions permutation A) (PermutationOrbit permutation→A) where
  forward letters:=Quotient.lift letters.val (fun _ _ same=>
    election_UEE_ENTIRE_invariant_SLOT_function_IS_CONSTANT_ON_EVERY_actual_ORBIT permutation letters same)
  backward colors:=⟨fun v=>colors (permutationOrbitOf permutation v),fun v=>congrArg colors (permutation_orbit_forward permutation v)⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse colors:=funext (fun orbit=>by induction orbit using Quotient.inductionOn with | h _=>rfl)

/-- Uniform actual orbit sizes multiply the sum of arbitrary orbit
weights. Both the partition and fibre sizes come from actual permutations. -/
theorem election_UEE_ENTIRE_uniform_SLOT_ORBITS_dilate_ALL_independent_weights
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (period : Nat)
    (uniform : ∀ v,ExactPermutationPeriod permutation v period) (weight : PermutationOrbit permutation→Nat) :
    (vertices.elements.map (fun v=>weight (permutationOrbitOf permutation v))).sum=
      period*((permutationOrbitListing vertices permutation).elements.map weight).sum := by
  let orbits:=permutationOrbitListing vertices permutation
  let fibres:=orbitVertexFiberListing vertices permutation
  let labels:=orbitVertexPartitionLabels permutation
  have transported:=weighted_sum_relabel vertices (sigmaListing orbits fibres) labels
    (fun v=>weight (permutationOrbitOf permutation v)) (fun part=>weight part.fst) (fun _=>rfl)
  have sizes:∀ orbit,(fibres orbit).elements.length=period:=fun orbit=>
    (cardinality_from_listing ⟨fibres orbit⟩ (fibres orbit)).symm.trans
      (uniform_permutation_orbit_fiber_count vertices permutation period uniform orbit)
  have summed:=weighted_sigma_sum orbits fibres (fun part=>weight part.fst)
  have each:∀ orbit,((fibres orbit).elements.map (fun _=>weight orbit)).sum=period*weight orbit:=by
    intro orbit
    rw [sum_map_constant,sizes]
  exact transported.trans (summed.trans ((congrArg List.sum (List.map_congr_left (fun orbit _=>each orbit))).trans
    (sum_map_mul_left_nat orbits.elements period weight)))

def electionUEERotationSlotPermutation (n : Nat) (positive : 0<n) (phase : Fin n) : LabelIso (Fin n) (Fin n):=
  (cyclicPermutation n positive).power phase.val

theorem election_UEE_ENTIRE_actual_ROTATION_SLOT_permutation_IS_literal_PHASE
    (n : Nat) (positive : 0<n) (phase i : Fin n) :
    (electionUEERotationSlotPermutation n positive phase).forward i=(cyclicPhaseLabels n positive phase).forward i := by
  apply Fin.ext
  exact cyclic_power_value n positive phase.val i

theorem election_UEE_ENTIRE_actual_ROTATION_has_EXACT_GCD_many_actual_ORBITS
    (n : Nat) (positive : 0<n) (phase : Fin n) :
    (permutationOrbitListing (finListing n) (electionUEERotationSlotPermutation n positive phase)).elements.length=Nat.gcd n phase.val := by
  let period:=n/Nat.gcd n phase.val
  have periodPositive:0<period:=Nat.div_gcd_pos_of_pos_left phase.val positive
  have count:=uniform_permutation_orbit_count (finListing n) (electionUEERotationSlotPermutation n positive phase) period
    (election_ring_phi_ENTIRE_actual_cyclic_rotation_HAS_exact_degree_div_GCD_period n positive phase.val)
  rw [cardinality_from_listing _ (finListing n),fin_listing_length] at count
  have factor:Nat.gcd n phase.val*period=n:=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left n phase.val))
  exact Nat.eq_of_mul_eq_mul_right periodPositive (count.symm.trans factor.symm)

noncomputable def electionUEERotationOrbitIndexLabels (n : Nat) (positive : 0<n) (phase : Fin n) :
    LabelIso (PermutationOrbit (electionUEERotationSlotPermutation n positive phase)) (Fin (Nat.gcd n phase.val)):=
  (listingLabelIso (permutationOrbitListing (finListing n) (electionUEERotationSlotPermutation n positive phase))).trans
    (finLabelIso (election_UEE_ENTIRE_actual_ROTATION_has_EXACT_GCD_many_actual_ORBITS n positive phase))

/-- BOTH actual fixed-slot functions/ALL independent GCD-letter words,
with no period or alphabet acceptance condition added to the target. -/
noncomputable def electionUEERotationInvariantWordLabels (n : Nat) (positive : 0<n) (phase : Fin n) (A : Type w) :
    LabelIso (ElectionUEEInvariantSlotFunctions (electionUEERotationSlotPermutation n positive phase) A)
      (Fin (Nat.gcd n phase.val)→A):=
  (electionUEEInvariantSlotOrbitFunctionLabels (electionUEERotationSlotPermutation n positive phase) A).trans {
    forward colors:=fun i=>colors ((electionUEERotationOrbitIndexLabels n positive phase).backward i)
    backward letters:=fun orbit=>letters ((electionUEERotationOrbitIndexLabels n positive phase).forward orbit)
    left_inverse colors:=funext (fun orbit=>congrArg colors ((electionUEERotationOrbitIndexLabels n positive phase).left_inverse orbit))
    right_inverse letters:=funext (fun i=>congrArg letters ((electionUEERotationOrbitIndexLabels n positive phase).right_inverse i))}

theorem election_UEE_ENTIRE_actual_ROTATION_fixed_WORD_has_EXACT_period_DILATED_independent_WORD_weight
    (n : Nat) (positive : 0<n) (phase : Fin n) {A : Type w} (weight : A→Nat)
    (letters : ElectionUEEInvariantSlotFunctions (electionUEERotationSlotPermutation n positive phase) A) :
    ((finListing n).elements.map (fun i=>weight (letters.val i))).sum=
      (n/Nat.gcd n phase.val)*((finListing (Nat.gcd n phase.val)).elements.map
        (fun i=>weight ((electionUEERotationInvariantWordLabels n positive phase A).forward letters i))).sum := by
  let permutation:=electionUEERotationSlotPermutation n positive phase
  let colors:=(electionUEEInvariantSlotOrbitFunctionLabels permutation A).forward letters
  let indices:=electionUEERotationOrbitIndexLabels n positive phase
  have dilated:=election_UEE_ENTIRE_uniform_SLOT_ORBITS_dilate_ALL_independent_weights (finListing n) permutation
    (n/Nat.gcd n phase.val) (election_ring_phi_ENTIRE_actual_cyclic_rotation_HAS_exact_degree_div_GCD_period n positive phase.val)
    (fun orbit=>weight (colors orbit))
  have regrouped:=weighted_sum_relabel (permutationOrbitListing (finListing n) permutation) (finListing (Nat.gcd n phase.val)) indices
    (fun orbit=>weight (colors orbit)) (fun i=>weight ((electionUEERotationInvariantWordLabels n positive phase A).forward letters i)) (by
      intro orbit
      change weight (colors orbit)=weight (colors (indices.backward (indices.forward orbit)))
      rw [indices.left_inverse])
  exact dilated.trans (congrArg (fun v=>(n/Nat.gcd n phase.val)*v) regrouped)

abbrev ElectionUEEIndexedChildWords (length mass : Nat):=
  {letters : Fin length→ElectionUEERootedChildClass//
    ((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (letters i))).sum=mass}

/-- Literal finite indexed words are the same ALL genuine child-class
words used by the proved SEQ stock, with an independently fixed length. -/
noncomputable def electionUEEIndexedChildWordListLabels (length mass : Nat) :
    LabelIso (ElectionUEEIndexedChildWords length mass)
      {word : ElectionUEEAllChildWords mass//word.val.length=length} where
  forward letters:=⟨⟨(finListing length).elements.map letters.val,by
    simpa only [List.map_map,Function.comp_def] using letters.property⟩,by simp only [List.length_map,fin_listing_length]⟩
  backward word:=by
    let letters:=fun i : Fin length=>word.val.val[(Fin.cast word.property.symm i).val]
    have recovers:(finListing length).elements.map letters=word.val.val:=by
      apply List.ext_getElem
      · simp only [List.length_map,fin_listing_length,word.property]
      · intro i left right
        simp only [List.getElem_map,finListing,List.getElem_finRange,letters,Fin.val_cast]
    refine ⟨letters,?_⟩
    have same:=congrArg (fun w : List ElectionUEERootedChildClass=>(w.map electionUEERootedChildClassWeight).sum) recovers
    rw [List.map_map] at same
    exact same.trans word.val.property
  left_inverse letters:=by
    apply Subtype.ext
    funext i
    simp only [List.getElem_map,finListing,List.getElem_finRange]
    exact congrArg letters.val (Fin.ext rfl)
  right_inverse word:=by
    apply Subtype.ext
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length,word.property]
    · intro i left right
      simp only [List.getElem_map,finListing,List.getElem_finRange,Fin.val_cast]

noncomputable def electionUEEIndexedChildWordsListing (length mass : Nat) : FiniteListing (ElectionUEEIndexedChildWords length mass):=
  let words:=subtypeListing (electionUEEAllChildWordsListing mass) (fun word=>word.val.length=length)
  let labels:=(electionUEEIndexedChildWordListLabels length mass).symm
  listingFromCover (words.elements.map labels.forward) (fun letters=>List.mem_map.mpr
    ⟨labels.backward letters,words.complete _,labels.right_inverse letters⟩)

noncomputable def electionUEEIndexedChildWordNumber (length mass : Nat) : Nat:=
  finiteCardinality ⟨electionUEEIndexedChildWordsListing length mass⟩

abbrev ElectionUEERotationFixedChildWords (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat):=
  {word : ElectionUEEIndexedChildWords n mass//∀ i,word.val ((cyclicPhaseLabels n positive phase).forward i)=word.val i}

noncomputable def electionUEERotationFixedChildWordsListing (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) :
    FiniteListing (ElectionUEERotationFixedChildWords n positive phase mass):=
  subtypeListing (electionUEEIndexedChildWordsListing n mass) _

noncomputable def electionUEERotationFixedChildWordNumber (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) : Nat:=
  finiteCardinality ⟨electionUEERotationFixedChildWordsListing n positive phase mass⟩

def electionUEERotationFixedChildWordInvariantLabels (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) :
    LabelIso (ElectionUEERotationFixedChildWords n positive phase mass)
      {letters : ElectionUEEInvariantSlotFunctions (electionUEERotationSlotPermutation n positive phase) ElectionUEERootedChildClass//
        ((finListing n).elements.map (fun i=>electionUEERootedChildClassWeight (letters.val i))).sum=mass} where
  forward word:=⟨⟨word.val.val,fun i=>by
    rw [election_UEE_ENTIRE_actual_ROTATION_SLOT_permutation_IS_literal_PHASE]
    exact word.property i⟩,word.val.property⟩
  backward letters:=⟨⟨letters.val.val,letters.property⟩,fun i=>by
    rw [←election_UEE_ENTIRE_actual_ROTATION_SLOT_permutation_IS_literal_PHASE]
    exact letters.val.property i⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- BOTH fixed words of exact original mass/ALL independent GCD-letter
words with the DERIVED period dilation. The target has no realizability or
fixed-word premise. -/
noncomputable def electionUEERotationFixedChildWordDilationLabels (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) :
    LabelIso (ElectionUEERotationFixedChildWords n positive phase mass)
      {letters : Fin (Nat.gcd n phase.val)→ElectionUEERootedChildClass//
        (n/Nat.gcd n phase.val)*((finListing (Nat.gcd n phase.val)).elements.map
          (fun i=>electionUEERootedChildClassWeight (letters i))).sum=mass}:=
  (electionUEERotationFixedChildWordInvariantLabels n positive phase mass).trans
    (restrictedLabelIso (electionUEERotationInvariantWordLabels n positive phase ElectionUEERootedChildClass) _ _ (fun letters=>
      Iff.of_eq (congrArg (fun value=>value=mass)
        (election_UEE_ENTIRE_actual_ROTATION_fixed_WORD_has_EXACT_period_DILATED_independent_WORD_weight n positive phase
          electionUEERootedChildClassWeight letters))))

/-- A positive dilation gives exactly the smaller independent weight
stock when divisibility holds. BOTH maps preserve every supplied letter. -/
def electionUEEDilatedIndexedChildWordLabels (length period mass : Nat) (positive : 0<period) (divides : period∣mass) :
    LabelIso {letters : Fin length→ElectionUEERootedChildClass//
        period*((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (letters i))).sum=mass}
      (ElectionUEEIndexedChildWords length (mass/period)) where
  forward letters:=⟨letters.val,by
    apply Nat.eq_of_mul_eq_mul_left positive
    exact letters.property.trans ((Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)).symm⟩
  backward word:=⟨word.val,by
    rw [word.property]
    exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

noncomputable def electionUEERotationFixedChildWordPeriodLabels (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat)
    (divides : n/Nat.gcd n phase.val∣mass) :
    LabelIso (ElectionUEERotationFixedChildWords n positive phase mass)
      (ElectionUEEIndexedChildWords (Nat.gcd n phase.val) (mass/(n/Nat.gcd n phase.val))):=
  (electionUEERotationFixedChildWordDilationLabels n positive phase mass).trans
    (electionUEEDilatedIndexedChildWordLabels (Nat.gcd n phase.val) (n/Nat.gcd n phase.val) mass
      (Nat.div_gcd_pos_of_pos_left phase.val positive) divides)

/-- ALL rotation fixed stocks are counted, including zero phase,
impossible periods and zero mass. There is no finite-prefix surrogate. -/
theorem election_UEE_ENTIRE_EVERY_actual_ROTATION_FIXED_genuine_CHILD_WORD_count_IS_EXACT_independent_PERIOD_WORD_count
    (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) :
    electionUEERotationFixedChildWordNumber n positive phase mass=
      if n/Nat.gcd n phase.val∣mass then
        electionUEEIndexedChildWordNumber (Nat.gcd n phase.val) (mass/(n/Nat.gcd n phase.val)) else 0 := by
  by_cases divides:n/Nat.gcd n phase.val∣mass
  · rw [ite_eq_left divides]
    let labels:=electionUEERotationFixedChildWordPeriodLabels n positive phase mass divides
    exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
  · rw [ite_eq_right divides]
    apply cardinality_empty
    intro word
    let reduced:=(electionUEERotationFixedChildWordDilationLabels n positive phase mass).forward word
    exact divides ⟨_,reduced.property.symm⟩

theorem election_UEE_ENTIRE_actual_ROTATION_GCD_IS_length_DIV_exact_ORDER
    (n : Nat) (positive : 0<n) (phase : Fin n) :
    Nat.gcd n phase.val=n/electionRMTRingRotationOrder n phase := by
  let period:=electionRMTRingRotationOrder n phase
  have positivePeriod:0<period:=Nat.div_gcd_pos_of_pos_left phase.val positive
  have divides:period∣n:=
    (election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree n positive phase).2.2
  have factor:Nat.gcd n phase.val*period=n:=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left n phase.val))
  exact (Nat.eq_of_mul_eq_mul_right positivePeriod ((Nat.div_mul_cancel divides).trans factor.symm)).symm

/-- The complete fixed-word count depends ONLY on the exact rotation
order, as required by the original CYC phi regrouping. -/
theorem election_UEE_ENTIRE_EVERY_actual_ROTATION_FIXED_genuine_WORD_count_DEPENDS_ONLY_ON_exact_ORDER
    (n : Nat) (positive : 0<n) (phase : Fin n) (mass : Nat) :
    electionUEERotationFixedChildWordNumber n positive phase mass=
      if electionRMTRingRotationOrder n phase∣mass then
        electionUEEIndexedChildWordNumber (n/electionRMTRingRotationOrder n phase) (mass/electionRMTRingRotationOrder n phase) else 0 := by
  have count:=election_UEE_ENTIRE_EVERY_actual_ROTATION_FIXED_genuine_CHILD_WORD_count_IS_EXACT_independent_PERIOD_WORD_count n positive phase mass
  have length:=election_UEE_ENTIRE_actual_ROTATION_GCD_IS_length_DIV_exact_ORDER n positive phase
  let period:=electionRMTRingRotationOrder n phase
  change electionUEERotationFixedChildWordNumber n positive phase mass=
    if period∣mass then electionUEEIndexedChildWordNumber (Nat.gcd n phase.val) (mass/period) else 0 at count
  change electionUEERotationFixedChildWordNumber n positive phase mass=
    if period∣mass then electionUEEIndexedChildWordNumber (n/period) (mass/period) else 0
  exact count.trans (by
    by_cases divides:period∣mass
    · rw [ite_eq_left divides,ite_eq_left divides,length]
    · rw [ite_eq_right divides,ite_eq_right divides])

/-- ENTIRE original alphabet, ALL actual phase rotations and EVERY mass:
the literal phase sum is exactly the complete phi/divisor sum of independent
genuine rooted-child words. These are derived fixed stocks, not assumed
cycle-index factors or a restricted grammar. -/
theorem election_UEE_ENTIRE_ALL_actual_ROTATION_FIXED_genuine_CHILD_WORD_counts_SUM_IS_complete_PHI_DIVISOR_SUM
    (n : Nat) (positive : 0<n) (mass : Nat) :
    ((finListing n).elements.map (fun phase=>electionUEERotationFixedChildWordNumber n positive phase mass)).sum=
      ((finListing n).elements.map (fun index=>if index.val+1∣n then
        electionAVBlockPhi (index.val+1)*(if index.val+1∣mass then
          electionUEEIndexedChildWordNumber (n/(index.val+1)) (mass/(index.val+1)) else 0) else 0)).sum := by
  let weight:=fun period=>if period∣mass then electionUEEIndexedChildWordNumber (n/period) (mass/period) else 0
  have each:∀ phase,electionUEERotationFixedChildWordNumber n positive phase mass=weight (electionRMTRingRotationOrder n phase):=
    fun phase=>election_UEE_ENTIRE_EVERY_actual_ROTATION_FIXED_genuine_WORD_count_DEPENDS_ONLY_ON_exact_ORDER n positive phase mass
  exact (congrArg List.sum (List.map_congr_left (fun phase _=>each phase))).trans
    (election_ring_phi_ENTIRE_ALL_actual_rotation_PHASE_weight_sum_IS_complete_SOURCE_PHI_divisor_sum n positive weight)

noncomputable def electionUEEIndexedChildWordRotate (n : Nat) (positive : 0<n) (mass : Nat)
    (phase : Fin n) (word : ElectionUEEIndexedChildWords n mass) : ElectionUEEIndexedChildWords n mass:=
  ⟨fun i=>word.val ((cyclicPhaseLabels n positive phase).forward i),
    (weighted_sum_relabel (finListing n) (finListing n) (cyclicPhaseLabels n positive phase)
      (fun i=>electionUEERootedChildClassWeight (word.val ((cyclicPhaseLabels n positive phase).forward i)))
      (fun i=>electionUEERootedChildClassWeight (word.val i)) (fun _=>rfl)).trans word.property⟩

/-- The actual finite group of phase rotations acts on the ENTIRE
independent exact-weight child-word stock. -/
noncomputable def electionUEEIndexedChildWordRotationAction (n : Nat) (positive : 0<n) (mass : Nat) :
    FiniteGroupAction (Fin n) (ElectionUEEIndexedChildWords n mass) := by
  letI : NeZero n:=⟨Nat.ne_of_gt positive⟩
  exact {
    one:=0
    multiply:=fun first second=>first+second
    inverse:=fun phase=>-phase
    one_multiply:=fun _=>by grind
    multiply_one:=fun _=>by grind
    multiply_assoc:=fun _ _ _=>by grind
    inverse_multiply:=fun _=>by grind
    multiply_inverse:=fun _=>by grind
    act:=electionUEEIndexedChildWordRotate n positive mass
    one_act:=fun word=>Subtype.ext (funext (fun i=>by change word.val (i+0)=word.val i;rw [Fin.add_zero]))
    multiply_act:=fun first second word=>Subtype.ext (funext (fun i=>by
      change word.val (i+(first+second))=word.val ((i+first)+second)
      exact congrArg word.val (by grind)))}

def electionUEEIndexedChildWordCyclicData (n : Nat) (size : 2≤n) {mass : Nat}
    (word : ElectionUEEIndexedChildWords n mass) : ElectionUEERootedProperCyclicWord:=⟨n,size,word.val⟩

/-- Actual group orbits and the previously proved independent literal
word-rotation relation coincide on the entire exact-weight stock. -/
theorem election_UEE_ENTIRE_actual_PHASE_ACTION_ORBIT_IFF_genuine_CYCLIC_WORD_ROTATION
    (n : Nat) (size : 2≤n) (mass : Nat) (first second : ElectionUEEIndexedChildWords n mass) :
    (groupActionOrbitSetoid (electionUEEIndexedChildWordRotationAction n (by omega) mass)).r first second↔
      ElectionUEERootedProperWordRotation (electionUEEIndexedChildWordCyclicData n size first)
        (electionUEEIndexedChildWordCyclicData n size second) := by
  letI : NeZero n:=⟨by omega⟩
  change (∃ phase : Fin n,electionUEEIndexedChildWordRotate n (by omega) mass phase first=second)↔
    (∃ same : n=n,∃ phase : Fin n,∀ i : Fin n,first.val i=second.val
      (Fin.cast same ((cyclicPhaseLabels n (by omega) phase).forward i)))
  constructor
  · rintro ⟨phase,same⟩
    refine ⟨rfl,-phase,fun i=>?_⟩
    have point:=congrFun (congrArg Subtype.val same) (i+(-phase))
    change first.val ((i+(-phase))+phase)=second.val (i+(-phase)) at point
    have cancel:(i+(-phase))+phase=i:=by grind
    rw [cancel] at point
    exact point
  · rintro ⟨_,phase,atoms⟩
    refine ⟨-phase,Subtype.ext (funext (fun i=>?_))⟩
    have point:=atoms (i+(-phase))
    change first.val (i+(-phase))=second.val ((i+(-phase))+phase) at point
    have cancel:(i+(-phase))+phase=i:=by grind
    rw [cancel] at point
    exact point

def electionUEEWordRotationActionFixedLabels (n : Nat) (positive : 0<n) (mass : Nat) (phase : Fin n) :
    LabelIso {word : ElectionUEEIndexedChildWords n mass//(electionUEEIndexedChildWordRotationAction n positive mass).act phase word=word}
      (ElectionUEERotationFixedChildWords n positive phase mass) where
  forward word:=⟨word.val,fun i=>congrFun (congrArg Subtype.val word.property) i⟩
  backward word:=⟨word.val,Subtype.ext (funext word.property)⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

abbrev ElectionUEECyclicLengthMassClasses (length mass : Nat):=
  {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassLength word=length ∧
    electionUEERootedProperCyclicWordClassWeight word=mass}

noncomputable def electionUEECyclicLengthMassClassCode (n : Nat) (size : 2≤n) (mass : Nat) :
    GroupActionOrbit (electionUEEIndexedChildWordRotationAction n (by omega) mass)→ElectionUEECyclicLengthMassClasses n mass:=
  Quotient.lift (fun word=>⟨Quotient.mk _ (electionUEEIndexedChildWordCyclicData n size word),rfl,word.property⟩) (by
    intro first second same
    apply Subtype.ext
    exact Quotient.sound ((election_UEE_ENTIRE_actual_PHASE_ACTION_ORBIT_IFF_genuine_CYCLIC_WORD_ROTATION n size mass first second).mp same))

theorem election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_INJECTIVE
    (n : Nat) (size : 2≤n) (mass : Nat)
    (first second : GroupActionOrbit (electionUEEIndexedChildWordRotationAction n (by omega) mass))
    (same : electionUEECyclicLengthMassClassCode n size mass first=electionUEECyclicLengthMassClassCode n size mass second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      exact Quotient.sound ((election_UEE_ENTIRE_actual_PHASE_ACTION_ORBIT_IFF_genuine_CYCLIC_WORD_ROTATION n size mass first second).mpr
        (Quotient.exact (congrArg Subtype.val same)))

theorem election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_SURJECTIVE
    (n : Nat) (size : 2≤n) (mass : Nat) (word : ElectionUEECyclicLengthMassClasses n mass) :
    ∃ source : GroupActionOrbit (electionUEEIndexedChildWordRotationAction n (by omega) mass),
      electionUEECyclicLengthMassClassCode n size mass source=word := by
  rcases word with ⟨word,length,weight⟩
  induction word using Quotient.inductionOn with
  | h word=>
    cases word with
    | mk m proper letters=>
      change m=n at length
      cases length
      exact ⟨Quotient.mk _ (⟨letters,weight⟩ : ElectionUEEIndexedChildWords n mass),rfl⟩

/-- BOTH actual rotation-orbit/genuine length-and-mass cyclic-class
maps and inverses; every independent class is retained. -/
noncomputable def electionUEECyclicLengthMassClassLabels (n : Nat) (size : 2≤n) (mass : Nat) :
    LabelIso (GroupActionOrbit (electionUEEIndexedChildWordRotationAction n (by omega) mass))
      (ElectionUEECyclicLengthMassClasses n mass) where
  forward:=electionUEECyclicLengthMassClassCode n size mass
  backward word:=Classical.choose (election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_SURJECTIVE n size mass word)
  left_inverse source:=election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_INJECTIVE n size mass _ source
    (Classical.choose_spec (election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_SURJECTIVE n size mass
      (electionUEECyclicLengthMassClassCode n size mass source)))
  right_inverse word:=Classical.choose_spec (election_UEE_ENTIRE_actual_PHASE_ORBIT_genuine_CYCLIC_LENGTH_MASS_CLASS_code_IS_SURJECTIVE n size mass word)

noncomputable def electionUEECyclicLengthMassClassesListing (n : Nat) (size : 2≤n) (mass : Nat) :
    FiniteListing (ElectionUEECyclicLengthMassClasses n mass):=
  let orbits:=groupActionOrbitListing (electionUEEIndexedChildWordRotationAction n (by omega) mass) (electionUEEIndexedChildWordsListing n mass)
  let labels:=electionUEECyclicLengthMassClassLabels n size mass
  listingFromCover (orbits.elements.map labels.forward) (fun word=>List.mem_map.mpr
    ⟨labels.backward word,orbits.complete _,labels.right_inverse word⟩)

noncomputable def electionUEECyclicLengthMassClassNumber (n : Nat) (size : 2≤n) (mass : Nat) : Nat:=
  finiteCardinality ⟨electionUEECyclicLengthMassClassesListing n size mass⟩

/-- ENTIRE genuine B alphabet, EVERY proper cycle length and EVERY
original population: scaled Burnside and the complete PHI divisor formula.
All fixed stocks, the group action and both class maps have been derived. -/
theorem election_UEE_ENTIRE_ALL_ORDER_genuine_CYCLIC_WORD_CLASS_count_HAS_EXACT_scaled_BURNSIDE_PHI_DIVISOR_formula
    (n : Nat) (size : 2≤n) (mass : Nat) :
    n*electionUEECyclicLengthMassClassNumber n size mass=
      ((finListing n).elements.map (fun index=>if index.val+1∣n then
        electionAVBlockPhi (index.val+1)*(if index.val+1∣mass then
          electionUEEIndexedChildWordNumber (n/(index.val+1)) (mass/(index.val+1)) else 0) else 0)).sum := by
  have positive:0<n:=by omega
  let action:=electionUEEIndexedChildWordRotationAction n positive mass
  let objects:=electionUEEIndexedChildWordsListing n mass
  let orbits:=groupActionOrbitListing action objects
  let classes:=electionUEECyclicLengthMassClassesListing n size mass
  let labels:=electionUEECyclicLengthMassClassLabels n size mass
  have orbitCount:orbits.elements.length=electionUEECyclicLengthMassClassNumber n size mass:=
    (cardinality_from_listing ⟨orbits⟩ orbits).symm.trans
      (cardinality_bijection ⟨orbits⟩ ⟨classes⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse)
  have fixedCount:∀ phase,(groupActionFixedPointListing action objects phase).elements.length=
      electionUEERotationFixedChildWordNumber n positive phase mass:=by
    intro phase
    let iso:=electionUEEWordRotationActionFixedLabels n positive mass phase
    exact (cardinality_from_listing ⟨groupActionFixedPointListing action objects phase⟩ _).symm.trans
      (cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse)
  have burnside:=finite_group_burnside_sum action (finListing n) objects
  rw [orbitCount,fin_listing_length] at burnside
  have fixedSum:
      ((finListing n).elements.map (fun phase=>(groupActionFixedPointListing action objects phase).elements.length)).sum=
        ((finListing n).elements.map (fun phase=>electionUEERotationFixedChildWordNumber n positive phase mass)).sum:=
    congrArg List.sum (List.map_congr_left (fun phase _=>fixedCount phase))
  exact (Nat.mul_comm n _).trans (burnside.symm.trans (fixedSum.trans
    (election_UEE_ENTIRE_ALL_actual_ROTATION_FIXED_genuine_CHILD_WORD_counts_SUM_IS_complete_PHI_DIVISOR_SUM n positive mass)))

end

section
open Classical

/-- Split the ENTIRE independent mass-valid cyclic-class stock by its
actual length. The proved positive-letter bound supplies the finite range. -/
noncomputable def electionUEECyclicClassLengthSplitLabels (mass : Nat) :
    LabelIso {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=mass}
      (Σ length : Fin (mass+1),ElectionUEECyclicLengthMassClasses length.val mass) where
  forward word:=⟨⟨electionUEERootedProperCyclicWordClassLength word.val,by
    have bound:=election_UEE_ENTIRE_EVERY_genuine_CYCLIC_WORD_CLASS_HAS_length_AT_LEAST_TWO_and_BOUNDED_BY_full_population word.val
    have weight:=word.property
    omega⟩,⟨word.val,rfl,word.property⟩⟩
  backward data:=⟨data.snd.val,data.snd.property.2⟩
  left_inverse _:=rfl
  right_inverse data:=by
    rcases data with ⟨⟨length,bound⟩,word,atLength,weight⟩
    dsimp
    cases atLength
    rfl

noncomputable def electionUEEProperCyclicMassClassesListing (mass : Nat) :
    FiniteListing {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=mass}:=by
  simpa only [fin_listing_length] using electionUEEProperCyclicWordClassListing (finListing mass)

def electionUEECyclicLengthMassFilterLabels (length mass : Nat) :
    LabelIso {word : {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=mass}//
        electionUEERootedProperCyclicWordClassLength word.val=length}
      (ElectionUEECyclicLengthMassClasses length mass) where
  forward word:=⟨word.val.val,word.property,word.val.property⟩
  backward word:=⟨⟨word.val,word.property.2⟩,word.property.1⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

noncomputable def electionUEEAllCyclicLengthMassClassesListing (length mass : Nat) :
    FiniteListing (ElectionUEECyclicLengthMassClasses length mass):=
  let filtered:=subtypeListing (electionUEEProperCyclicMassClassesListing mass)
    (fun word=>electionUEERootedProperCyclicWordClassLength word.val=length)
  let labels:=electionUEECyclicLengthMassFilterLabels length mass
  listingFromCover (filtered.elements.map labels.forward) (fun word=>List.mem_map.mpr
    ⟨labels.backward word,filtered.complete _,labels.right_inverse word⟩)

noncomputable def electionUEEAllCyclicLengthMassClassNumber (length mass : Nat) : Nat:=
  finiteCardinality ⟨electionUEEAllCyclicLengthMassClassesListing length mass⟩

theorem election_UEE_ENTIRE_ALL_LENGTH_cyclic_MASS_CLASS_count_at_PROPER_length_IS_same_actual_BURNSIDE_CLASS_count
    (length mass : Nat) (proper : 2≤length) :
    electionUEEAllCyclicLengthMassClassNumber length mass=electionUEECyclicLengthMassClassNumber length proper mass := rfl

theorem election_UEE_ENTIRE_ALL_LENGTH_cyclic_MASS_CLASS_count_BELOW_TWO_or_ABOVE_population_IS_ZERO
    (length mass : Nat) (outside : length<2 ∨ mass<length) : electionUEEAllCyclicLengthMassClassNumber length mass=0 := by
  apply cardinality_empty
  intro word
  have bound:=election_UEE_ENTIRE_EVERY_genuine_CYCLIC_WORD_CLASS_HAS_length_AT_LEAST_TWO_and_BOUNDED_BY_full_population word.val
  have atLength:=word.property.1
  have atMass:=word.property.2
  rcases outside with small|large <;> omega

/-- ENTIRE original proper-block class count, on EVERY original stock,
is exactly the sum of ALL independent cyclic length/mass class counts.
All length bounds and all inverse maps have been derived from original graphs. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_complete_actual_CYCLIC_LENGTH_sum
    {V : Type} (vertices : FiniteListing V) :
    electionUEEOriginalBlockMarkedClassNumber vertices=
      ((finListing (vertices.elements.length+1)).elements.map
        (fun length=>electionUEEAllCyclicLengthMassClassNumber length.val vertices.elements.length)).sum := by
  let mass:=vertices.elements.length
  let fibres:=fun length : Fin (mass+1)=>electionUEEAllCyclicLengthMassClassesListing length.val mass
  let all:=sigmaListing (finListing (mass+1)) fibres
  let labels:=(electionUEEOriginalProperBlockCyclicWordClassLabels vertices).trans (electionUEECyclicClassLengthSplitLabels mass)
  have counted:electionUEEOriginalBlockMarkedClassNumber vertices=finiteCardinality ⟨all⟩:=
    cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (cardinality_sigma (finListing (mass+1)) (fun length=>⟨fibres length⟩) ⟨all⟩)

abbrev ElectionUEEIndexedChildHeadTailStock (length mass : Nat):=
  Σ degree : Fin (mass+1),{atom : ElectionUEERootedChildClass//electionUEERootedChildClassWeight atom=degree.val} ×
    ElectionUEEIndexedChildWords length (mass-degree.val)

theorem election_UEE_ENTIRE_indexed_CHILD_WORD_weight_splits_INTO_actual_HEAD_and_complete_TAIL
    (length : Nat) (letters : Fin (length+1)→ElectionUEERootedChildClass) :
    ((finListing (length+1)).elements.map (fun i=>electionUEERootedChildClassWeight (letters i))).sum=
      electionUEERootedChildClassWeight (letters ⟨0,by omega⟩)+
        ((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (letters i.succ))).sum := by
  simp only [finListing,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  rw [show (0 : Fin (length+1))=⟨0,by omega⟩ from Fin.ext (Nat.zero_mod _)]

/-- BOTH head/tail allocation maps at independently fixed length AND
mass. The head grade is the actual child population and the complete tail
uses the exact remaining original stock. -/
noncomputable def electionUEEIndexedChildWordToHeadTail (length mass : Nat)
    (word : ElectionUEEIndexedChildWords (length+1) mass) : ElectionUEEIndexedChildHeadTailStock length mass := by
  let head:=word.val ⟨0,by omega⟩
  have total:=election_UEE_ENTIRE_indexed_CHILD_WORD_weight_splits_INTO_actual_HEAD_and_complete_TAIL length word.val
  rw [word.property] at total
  change mass=electionUEERootedChildClassWeight head+
    ((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (word.val i.succ))).sum at total
  have bound:electionUEERootedChildClassWeight head≤mass:=by omega
  refine ⟨⟨electionUEERootedChildClassWeight head,by omega⟩,⟨head,rfl⟩,⟨(fun i=>word.val i.succ),?_⟩⟩
  change ((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (word.val i.succ))).sum=
    mass-electionUEERootedChildClassWeight head
  omega

noncomputable def electionUEEIndexedChildWordFromHeadTail (length mass : Nat)
    (data : ElectionUEEIndexedChildHeadTailStock length mass) : ElectionUEEIndexedChildWords (length+1) mass := by
  let letters:Fin (length+1)→ElectionUEERootedChildClass:=Fin.cases data.snd.fst.val data.snd.snd.val
  refine ⟨letters,?_⟩
  rw [election_UEE_ENTIRE_indexed_CHILD_WORD_weight_splits_INTO_actual_HEAD_and_complete_TAIL]
  change electionUEERootedChildClassWeight data.snd.fst.val+
    ((finListing length).elements.map (fun i=>electionUEERootedChildClassWeight (data.snd.snd.val i))).sum=mass
  rw [data.snd.fst.property,data.snd.snd.property]
  have bound:=data.fst.isLt
  omega

noncomputable def electionUEEIndexedChildWordHeadTailLabels (length mass : Nat) :
    LabelIso (ElectionUEEIndexedChildWords (length+1) mass) (ElectionUEEIndexedChildHeadTailStock length mass) where
  forward:=electionUEEIndexedChildWordToHeadTail length mass
  backward:=electionUEEIndexedChildWordFromHeadTail length mass
  left_inverse word:=by
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero=>rfl
    | succ i=>rfl
  right_inverse data:=by
    have position:(electionUEEIndexedChildWordToHeadTail length mass
        (electionUEEIndexedChildWordFromHeadTail length mass data)).fst=data.fst:=by
      apply Fin.ext
      exact data.snd.fst.property
    have ext:∀ a b : ElectionUEEIndexedChildHeadTailStock length mass,a.fst=b.fst→
        a.snd.fst.val=b.snd.fst.val→(∀ i,a.snd.snd.val i=b.snd.snd.val i)→a=b:=by
      rintro ⟨i,head,tail⟩ ⟨j,otherHead,otherTail⟩ same heads tails
      cases same
      exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext heads) (Subtype.ext (funext tails)))
    exact ext _ data position rfl (fun _=>rfl)

/-- Every finite head grade and complete independent tail is counted;
the zero-grade head stock is the genuine empty B[0] stock. -/
theorem election_UEE_ENTIRE_ALL_ORDER_indexed_CHILD_WORD_count_IS_genuine_GRADED_HEAD_TAIL_convolution
    (length mass : Nat) : electionUEEIndexedChildWordNumber (length+1) mass=
      ((finListing (mass+1)).elements.map (fun degree=>electionUEEActualGradedChildNumber degree.val*
        electionUEEIndexedChildWordNumber length (mass-degree.val))).sum := by
  let fibres:=fun degree : Fin (mass+1)=>productListing (electionUEEGradedChildClassListing degree.val)
    (electionUEEIndexedChildWordsListing length (mass-degree.val))
  let all:=sigmaListing (finListing (mass+1)) fibres
  let labels:=electionUEEIndexedChildWordHeadTailLabels length mass
  have counted:electionUEEIndexedChildWordNumber (length+1) mass=finiteCardinality ⟨all⟩:=
    cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have summed:=cardinality_sigma (finListing (mass+1)) (fun degree=>⟨fibres degree⟩) ⟨all⟩
  have products:∀ degree : Fin (mass+1),finiteCardinality ⟨fibres degree⟩=
      electionUEEActualGradedChildNumber degree.val*electionUEEIndexedChildWordNumber length (mass-degree.val):=
    fun _=>cardinality_product _ _ _
  exact counted.trans (summed.trans (congrArg List.sum (List.map_congr_left (fun degree _=>products degree))))

theorem election_UEE_ENTIRE_genuine_EMPTY_indexed_CHILD_WORD_stock_HAS_ONE_zero_mass_word :
    electionUEEIndexedChildWordNumber 0 0=1 := by
  let empty:ElectionUEEIndexedChildWords 0 0:=⟨fun i=>Fin.elim0 i,rfl⟩
  have unique:∀ word : ElectionUEEIndexedChildWords 0 0,word=empty:=
    fun word=>Subtype.ext (funext (fun i=>Fin.elim0 i))
  let listing:FiniteListing (ElectionUEEIndexedChildWords 0 0):=
    ⟨[empty],by simp,fun word=>List.mem_singleton.mpr (unique word)⟩
  rw [electionUEEIndexedChildWordNumber,cardinality_from_listing _ listing]
  rfl

theorem election_UEE_ENTIRE_genuine_EMPTY_indexed_CHILD_WORD_stock_HAS_ZERO_positive_mass_words
    (mass : Nat) : electionUEEIndexedChildWordNumber 0 (mass+1)=0 := by
  apply cardinality_empty
  intro word
  have total:=word.property
  change 0=mass+1 at total
  omega

/-- ENTIRE genuine rooted-child alphabet at EVERY length and degree:
independent indexed word counts are EXACT coefficients of B(x)^length.
Both original head/tail maps supply the Cauchy convolution; B is the actual
original rooted graph-class series, not a grammar-defined substitute. -/
theorem election_UEE_ENTIRE_ALL_ORDER_independent_indexed_CHILD_WORD_count_IS_genuine_original_B_POWER_coefficient
    (length mass : Nat) : (electionUEEIndexedChildWordNumber length mass : Rat)=
      rationalSeriesPower electionUEEOriginalChildRationalSeries length mass := by
  induction length generalizing mass with
  | zero=>
    cases mass with
    | zero=>rw [election_UEE_ENTIRE_genuine_EMPTY_indexed_CHILD_WORD_stock_HAS_ONE_zero_mass_word];rfl
    | succ mass=>rw [election_UEE_ENTIRE_genuine_EMPTY_indexed_CHILD_WORD_stock_HAS_ZERO_positive_mass_words];rfl
  | succ length ih=>
    rw [election_UEE_ENTIRE_ALL_ORDER_indexed_CHILD_WORD_count_IS_genuine_GRADED_HEAD_TAIL_convolution,
      election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map]
    simp only [Function.comp_def,Rat.natCast_mul,ih]
    change rationalSeriesProduct electionUEEOriginalChildRationalSeries
      (rationalSeriesPower electionUEEOriginalChildRationalSeries length) mass=
        rationalSeriesProduct (rationalSeriesPower electionUEEOriginalChildRationalSeries length)
          electionUEEOriginalChildRationalSeries mass
    exact congrFun (election_UEE_ENTIRE_rational_CAUCHY_product_commutes _ _) mass

noncomputable def electionUEEProperCyclePhiPowerCoefficient (length mass : Nat) : Rat:=
  if 2≤length then mkRat 1 length*RatPrefixSum length (fun index=>if index+1∣length then
    (electionAVBlockPhi (index+1) : Rat)*(if index+1∣mass then
      rationalSeriesPower electionUEEOriginalChildRationalSeries (length/(index+1)) (mass/(index+1)) else 0) else 0) else 0

/-- The scaled ALL-order Burnside count is now expressed in genuine
original B-power coefficients, rather than an unevaluated word-cardinality
factor. No alphabet or physical population has been changed. -/
theorem election_UEE_ENTIRE_ALL_ORDER_cyclic_LENGTH_class_count_scaled_IS_genuine_B_POWER_PHI_sum
    (length mass : Nat) (proper : 2≤length) :
    (length : Rat)*(electionUEEAllCyclicLengthMassClassNumber length mass : Rat)=
      RatPrefixSum length (fun index=>if index+1∣length then (electionAVBlockPhi (index+1) : Rat)*
        (if index+1∣mass then rationalSeriesPower electionUEEOriginalChildRationalSeries (length/(index+1)) (mass/(index+1)) else 0) else 0) := by
  have scaled:=congrArg (fun value : Nat=>(value : Rat))
    (election_UEE_ENTIRE_ALL_ORDER_genuine_CYCLIC_WORD_CLASS_count_HAS_EXACT_scaled_BURNSIDE_PHI_DIVISOR_formula length proper mass)
  rw [Rat.natCast_mul] at scaled
  change (length : Rat)*(electionUEEAllCyclicLengthMassClassNumber length mass : Rat)=_ at scaled
  refine scaled.trans ?_
  rw [election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  change ((if index.val+1∣length then electionAVBlockPhi (index.val+1)*
      (if index.val+1∣mass then electionUEEIndexedChildWordNumber (length/(index.val+1)) (mass/(index.val+1)) else 0) else 0 : Nat) : Rat)=_
  dsimp only
  by_cases first:index.val+1∣length
  · rw [ite_eq_left first,ite_eq_left first,Rat.natCast_mul]
    by_cases second:index.val+1∣mass
    · rw [ite_eq_left second,ite_eq_left second,
        election_UEE_ENTIRE_ALL_ORDER_independent_indexed_CHILD_WORD_count_IS_genuine_original_B_POWER_coefficient]
    · rw [ite_eq_right second,ite_eq_right second]
      rfl
  · rw [ite_eq_right first,ite_eq_right first]
    rfl

theorem election_UEE_ENTIRE_ALL_LENGTH_actual_CYCLIC_class_count_IS_EXACT_genuine_B_POWER_PHI_coefficient
    (length mass : Nat) : (electionUEEAllCyclicLengthMassClassNumber length mass : Rat)=
      electionUEEProperCyclePhiPowerCoefficient length mass := by
  by_cases proper:2≤length
  · rw [electionUEEProperCyclePhiPowerCoefficient,ite_eq_left proper]
    have scaled:=election_UEE_ENTIRE_ALL_ORDER_cyclic_LENGTH_class_count_scaled_IS_genuine_B_POWER_PHI_sum length mass proper
    have cancel:mkRat 1 length*((length : Rat)*(electionUEEAllCyclicLengthMassClassNumber length mass : Rat))=
        (electionUEEAllCyclicLengthMassClassNumber length mass : Rat):=by
      rw [←Rat.mul_assoc,rational_reciprocal_nat_cancel length (by omega),Rat.one_mul]
    exact cancel.symm.trans (congrArg (fun value=>mkRat 1 length*value) scaled)
  · rw [electionUEEProperCyclePhiPowerCoefficient,ite_eq_right proper,
      election_UEE_ENTIRE_ALL_LENGTH_cyclic_MASS_CLASS_count_BELOW_TWO_or_ABOVE_population_IS_ZERO length mass (Or.inl (by omega))]
    rfl

/-- ENTIRE original proper-block count at EVERY original population:
the complete bounded-length PHI/B-power formula is derived from both whole
graph/class inverse maps, true rotation fixed stocks and genuine B atoms. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_EXACT_complete_PHI_B_POWER_formula
    {V : Type} (vertices : FiniteListing V) :
    (electionUEEOriginalBlockMarkedClassNumber vertices : Rat)=
      RatPrefixSum (vertices.elements.length+1) (fun length=>electionUEEProperCyclePhiPowerCoefficient length vertices.elements.length) := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_complete_actual_CYCLIC_LENGTH_sum,
    election_UEE_ENTIRE_finite_NAT_count_SUM_cast_to_RATIONAL,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun length _=>
    election_UEE_ENTIRE_ALL_LENGTH_actual_CYCLIC_class_count_IS_EXACT_genuine_B_POWER_PHI_coefficient length.val vertices.elements.length))

/-- The genuine nonempty unrooted species, on the unchanged original
graph-isomorphism class stock. Its nonempty-carrier condition is explicit;
the raw empty-carrier unmarked graph class is not counted as U[0]. -/
abbrev ElectionUEENonemptyOriginalUnmarkedClasses {V : Type} (vertices : FiniteListing V):=
  {graph : Quotient (electionUEEOriginalUnmarkedGraphIsomorphismSetoid vertices)//Nonempty V}

noncomputable def electionUEENonemptyOriginalUnmarkedClassesListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionUEENonemptyOriginalUnmarkedClasses vertices):=
  subtypeListing (quotientListing (electionUEEOriginalUnmarkedGraphListing vertices)
    (electionUEEOriginalUnmarkedGraphIsomorphismSetoid vertices)) (fun _=>Nonempty V)

def electionUEENonemptyOriginalUnmarkedClassLabels {V : Type} (vertices : FiniteListing V) (root : V) :
    LabelIso (Quotient (electionUEEOriginalUnmarkedGraphIsomorphismSetoid vertices))
      (ElectionUEENonemptyOriginalUnmarkedClasses vertices) where
  forward graph:=⟨graph,⟨root⟩⟩
  backward graph:=graph.val
  left_inverse _:=rfl
  right_inverse _:=rfl

noncomputable def electionUEEOriginalNonemptyUnrootedClassNumber (mass : Nat) : Nat:=
  finiteCardinality ⟨electionUEENonemptyOriginalUnmarkedClassesListing (finListing mass)⟩

theorem election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO :
    electionUEEOriginalNonemptyUnrootedClassNumber 0=0 := by
  apply cardinality_empty
  intro graph
  obtain ⟨vertex⟩:=graph.property
  exact Fin.elim0 vertex

theorem election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_positive_count_IS_ENTIRE_original_GRAPH_CLASS_count
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedClassNumber (mass+1)=
      electionUEEOriginalUnmarkedClassNumber (finListing (mass+1)) := by
  let labels:=electionUEENonemptyOriginalUnmarkedClassLabels (finListing (mass+1)) ⟨0,Nat.zero_lt_succ mass⟩
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

/-- The complete original nonempty unrooted stock, including ZERO,
inherits exact graph-class dissymmetry. No empty-carrier graph is silently
substituted for the manuscript/source U[0] boundary. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_plus_INCIDENCE_IS_genuine_B_plus_PROPER_BLOCK
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedClassNumber mass+
      electionUEEOriginalIncidenceMarkedClassNumber (finListing mass)=
      electionUEEActualGradedChildNumber mass+electionUEEOriginalBlockMarkedClassNumber (finListing mass) := by
  cases mass with
  | zero=>
    rw [election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO,
      election_UEE_ENTIRE_original_INCIDENCE_graph_CLASS_count_EMPTY_population_IS_ZERO,
      election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO,
      election_UEE_ENTIRE_original_PROPER_BLOCK_GRAPH_CLASS_count_BELOW_TWO_vertices_IS_ZERO (finListing 0) (by rw [fin_listing_length];decide)]
  | succ mass=>
    rw [election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_positive_count_IS_ENTIRE_original_GRAPH_CLASS_count,
      election_UEE_ENTIRE_actual_graded_CHILD_count_IS_original_ROOTED_count_SHIFT_B_EQUALS_xA]
    exact election_UEE_ENTIRE_ALL_ORDER_original_UNROOTED_GRAPH_CLASS_plus_INCIDENCE_IS_original_ROOTED_A_plus_PROPER_BLOCK_CLASS mass

noncomputable def electionUEEOriginalNonemptyUnrootedRationalSeries : RationalSeries:=
  fun mass=>(electionUEEOriginalNonemptyUnrootedClassNumber mass : Rat)

theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_series_IS_genuine_B_plus_PROPER_BLOCK_minus_B_TIMES_S
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedRationalSeries mass=
      electionUEEOriginalChildRationalSeries mass+(electionUEEOriginalBlockMarkedClassNumber (finListing mass) : Rat)-
        rationalSeriesProduct electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries mass := by
  have actual:=congrArg (fun value : Nat=>(value : Rat))
    (election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_plus_INCIDENCE_IS_genuine_B_plus_PROPER_BLOCK mass)
  simp only [Rat.natCast_add] at actual
  have subtract: (electionUEEOriginalNonemptyUnrootedClassNumber mass : Rat)=
      (electionUEEActualGradedChildNumber mass : Rat)+(electionUEEOriginalBlockMarkedClassNumber (finListing mass) : Rat)-
        (electionUEEOriginalIncidenceMarkedClassNumber (finListing mass) : Rat):=
    Rat.add_sub_cancel.symm.trans (congrArg (fun value=>value-(electionUEEOriginalIncidenceMarkedClassNumber (finListing mass) : Rat)) actual)
  have incidence:=congrFun election_UEE_ENTIRE_original_INCIDENCE_CLASS_rational_series_IS_genuine_B_TIMES_S mass
  change (electionUEEOriginalIncidenceMarkedClassNumber (finListing mass) : Rat)=_ at incidence
  rw [incidence] at subtract
  exact subtract

/-- ENTIRE original nonempty unrooted U count, at ALL orders including
ZERO, in the explicit genuine-B-power PHI formula with its real incidence
term. The logarithmic reindexing and actual PROGRAM port remain separate. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_complete_PHI_B_POWER_minus_INCIDENCE_formula
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedRationalSeries mass=
      electionUEEOriginalChildRationalSeries mass+
        RatPrefixSum (mass+1) (fun length=>electionUEEProperCyclePhiPowerCoefficient length mass)-
          rationalSeriesProduct electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries mass := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_series_IS_genuine_B_plus_PROPER_BLOCK_minus_B_TIMES_S,
    election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_EXACT_complete_PHI_B_POWER_formula,fin_listing_length]

end

section
open Classical

/-- The literal complete formal power expansion used by the supplied
log1minus_inv helper. Its logarithmic interpretation is a separate theorem. -/
def electionUEEInverseLogPowerSeries (content : RationalSeries) : RationalSeries:=
  fun degree=>RatPrefixSum degree (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) degree)

def electionUEEPhiPowerCycleCoefficient (content : RationalSeries) (mass : Nat) : Rat:=
  RatPrefixSum mass (fun index=>mkRat 1 (index+1)*RatPrefixSum (index+1) (fun divisor=>
    if divisor+1∣index+1 then (electionAVBlockPhi (divisor+1) : Rat)*(if divisor+1∣mass then
      rationalSeriesPower content ((index+1)/(divisor+1)) (mass/(divisor+1)) else 0) else 0))

theorem election_UEE_ENTIRE_positive_product_reciprocal_SPLITS_into_two_actual_reciprocals (first second : Nat) :
    mkRat 1 (first*second)=mkRat 1 first*mkRat 1 second := by
  rw [Rat.mkRat_mul_mkRat,Int.one_mul]

theorem election_UEE_ENTIRE_RATIONAL_prefix_SCALE_left (length : Nat) (scalar : Rat) (weight : Nat→Rat) :
    RatPrefixSum length (fun i=>scalar*weight i)=scalar*RatPrefixSum length weight:=
  rational_sum_scale_left (List.finRange length) (fun i=>weight i.val) scalar

/-- ENTIRE finite length=k*r reindexing, with all divisibility tests and
exact truncation bounds retained. No rooted-graph, integrality or guessed
grammar premise is required for the algebraic identity. -/
theorem election_UEE_ENTIRE_ALL_ORDER_PHI_B_POWER_length_sum_IS_complete_PHI_weighted_inverse_LOG_POWER_expansion
    (content : RationalSeries) (mass : Nat) :
    electionUEEPhiPowerCycleCoefficient content mass=
      RatPrefixSum mass (fun index=>if index+1∣mass then
        (electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*electionUEEInverseLogPowerSeries content (mass/(index+1)) else 0) := by
  let weight:=fun divisor length=>mkRat 1 (divisor*length)*(electionAVBlockPhi divisor : Rat)*
    (if divisor∣mass then rationalSeriesPower content length (mass/divisor) else 0)
  have reindex:=positive_product_divisor_whole_rational_reindex mass weight
  have grouped:electionUEEPhiPowerCycleCoefficient content mass=
      RatPrefixSum mass (fun product=>RatPrefixSum (product+1) (fun divisor=>
        if divisor+1∣product+1 then weight (divisor+1) ((product+1)/(divisor+1)) else 0)) := by
    apply rat_prefix_sum_congr
    intro product within
    change mkRat 1 (product+1)*RatPrefixSum (product+1) (fun divisor=>
      if divisor+1∣product+1 then (electionAVBlockPhi (divisor+1) : Rat)*(if divisor+1∣mass then
        rationalSeriesPower content ((product+1)/(divisor+1)) (mass/(divisor+1)) else 0) else 0)=_
    rw [←election_UEE_ENTIRE_RATIONAL_prefix_SCALE_left]
    apply rat_prefix_sum_congr
    intro divisor bound
    by_cases divides:divisor+1∣product+1
    · rw [ite_eq_left divides,ite_eq_left divides]
      have factor:(divisor+1)*((product+1)/(divisor+1))=product+1:=
        (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
      dsimp only [weight]
      rw [factor,Rat.mul_assoc]
    · rw [ite_eq_right divides,ite_eq_right divides,Rat.mul_zero]
  refine grouped.trans (reindex.symm.trans ?_)
  apply rat_prefix_sum_congr
  intro divisor bound
  by_cases divides:divisor+1∣mass
  · rw [ite_eq_left divides]
    change RatPrefixSum (mass/(divisor+1)) (fun index=>weight (divisor+1) (index+1))=
      ((electionAVBlockPhi (divisor+1) : Rat)*mkRat 1 (divisor+1))*
        RatPrefixSum (mass/(divisor+1)) (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) (mass/(divisor+1)))
    rw [←election_UEE_ENTIRE_RATIONAL_prefix_SCALE_left]
    apply rat_prefix_sum_congr
    intro index within
    dsimp only [weight]
    rw [ite_eq_left divides,election_UEE_ENTIRE_positive_product_reciprocal_SPLITS_into_two_actual_reciprocals,
      Rat.mul_comm (mkRat 1 (divisor+1)*mkRat 1 (index+1)) (electionAVBlockPhi (divisor+1) : Rat)]
    simp only [Rat.mul_assoc]
  · rw [ite_eq_right divides]
    apply election_sparse_rational_ENTIRE_sum_zero
    intro index member
    change weight (divisor+1) (index.val+1)=0
    dsimp only [weight]
    rw [ite_eq_right divides,Rat.mul_zero]

theorem election_UEE_ENTIRE_rational_SERIES_ONE_left_PRODUCT_IS_identity (content : RationalSeries) :
    rationalSeriesProduct rationalSeriesOne content=content := by
  funext degree
  let origin:Fin (degree+1):=⟨0,Nat.zero_lt_succ degree⟩
  have each:∀ index : Fin (degree+1),rationalSeriesOne index.val*content (degree-index.val)=
      if index=origin then content degree else 0:=by
    intro index
    by_cases same:index=origin
    · cases same
      change (if 0=0 then (1 : Rat) else 0)*content (degree-0)=_
      rw [ite_eq_left rfl,ite_eq_left rfl,Nat.sub_zero,Rat.one_mul]
    · have positive:index.val≠0:=fun zero=>same (Fin.ext zero)
      change (if index.val=0 then (1 : Rat) else 0)*content (degree-index.val)=_
      rw [ite_eq_right positive,ite_eq_right same,Rat.zero_mul]
  change ((finListing (degree+1)).elements.map (fun index=>rationalSeriesOne index.val*content (degree-index.val))).sum=content degree
  rw [congrArg List.sum (List.map_congr_left (fun index _=>each index))]
  exact election_sparse_rational_ENTIRE_sum_single (finListing (degree+1)).elements (finListing (degree+1)).nodup origin
    ((finListing (degree+1)).complete origin) (content degree)

theorem election_UEE_ENTIRE_actual_SERIES_POWER_ONE_IS_identity (content : RationalSeries) :
    rationalSeriesPower content 1=content :=
  election_UEE_ENTIRE_rational_SERIES_ONE_left_PRODUCT_IS_identity content

theorem election_UEE_ENTIRE_RATIONAL_prefix_sum_IS_first_term_plus_ALL_positive_terms
    (length : Nat) (weight : Nat→Rat) : RatPrefixSum (length+1) weight=
      weight 0+RatPrefixSum length (fun index=>weight (index+1)) := by
  unfold RatPrefixSum
  rw [List.finRange_succ]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Fin.val_zero,Fin.val_succ]

theorem election_UEE_ENTIRE_RATIONAL_positive_prefix_ZERO_indicator_sum
    (length : Nat) (positive : 0<length) (value : Rat) :
    RatPrefixSum length (fun index=>if index=0 then value else 0)=value := by
  cases length with
  | zero=>omega
  | succ length=>
    rw [election_UEE_ENTIRE_RATIONAL_prefix_sum_IS_first_term_plus_ALL_positive_terms,ite_eq_left rfl]
    have tail:RatPrefixSum length (fun index=>if index+1=0 then value else 0)=0:=by
      apply election_sparse_rational_ENTIRE_sum_zero
      intro index member
      exact ite_eq_right (by omega)
    rw [tail,Rat.add_zero]

theorem election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO : electionUEEOriginalChildRationalSeries 0=0 := by
  change (electionUEEActualGradedChildNumber 0 : Rat)=0
  rw [election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO]
  rfl

/-- The sole length-one contribution is the actual B coefficient.
This separates it from the genuine proper-block population >=2. -/
theorem election_UEE_ENTIRE_PHI_length_ONE_contribution_IS_EXACT_genuine_single_LETTER_B (mass : Nat) :
    mkRat 1 1*RatPrefixSum 1 (fun divisor=>if divisor+1∣1 then (electionAVBlockPhi (divisor+1) : Rat)*
      (if divisor+1∣mass then rationalSeriesPower electionUEEOriginalChildRationalSeries (1/(divisor+1)) (mass/(divisor+1)) else 0) else 0)=
      electionUEEOriginalChildRationalSeries mass := by
  have unit:mkRat 1 1=(1 : Rat):=by decide
  simp only [RatPrefixSum,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,List.sum_cons,List.sum_nil,Fin.val_zero,Nat.zero_add,Nat.div_one,
    election_AV_ring_matrix_ENTIRE_actual_PHI_ONE]
  change mkRat 1 1*((if 1∣1 then (1 : Rat)*(if 1∣mass then
    rationalSeriesPower electionUEEOriginalChildRationalSeries 1 mass else 0) else 0)+0)=_
  rw [unit,ite_eq_left (Nat.one_dvd 1),ite_eq_left (Nat.one_dvd mass),Rat.add_zero,Rat.one_mul,Rat.one_mul,
    election_UEE_ENTIRE_actual_SERIES_POWER_ONE_IS_identity]

/-- Adding the single-letter B stock to the ENTIRE genuine original
proper-block count gives exactly the complete positive-length CYC sum. -/
theorem election_UEE_ENTIRE_original_B_plus_ENTIRE_original_PROPER_BLOCK_count_IS_complete_PHI_POWER_CYC_sum
    (mass : Nat) : electionUEEOriginalChildRationalSeries mass+
      RatPrefixSum (mass+1) (fun length=>electionUEEProperCyclePhiPowerCoefficient length mass)=
      electionUEEPhiPowerCycleCoefficient electionUEEOriginalChildRationalSeries mass := by
  have shifted:RatPrefixSum (mass+1) (fun length=>electionUEEProperCyclePhiPowerCoefficient length mass)=
      RatPrefixSum mass (fun index=>electionUEEProperCyclePhiPowerCoefficient (index+1) mass):=by
    rw [election_UEE_ENTIRE_RATIONAL_prefix_sum_IS_first_term_plus_ALL_positive_terms]
    change 0+RatPrefixSum mass (fun index=>electionUEEProperCyclePhiPowerCoefficient (index+1) mass)=_
    exact Rat.zero_add _
  rw [shifted]
  cases mass with
  | zero=>
    rw [election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO]
    change (0 : Rat)+0=0
    exact Rat.zero_add 0
  | succ mass=>
    have each:∀ index : Fin (mass+1),
        mkRat 1 (index.val+1)*RatPrefixSum (index.val+1) (fun divisor=>if divisor+1∣index.val+1 then
          (electionAVBlockPhi (divisor+1) : Rat)*(if divisor+1∣mass+1 then
            rationalSeriesPower electionUEEOriginalChildRationalSeries ((index.val+1)/(divisor+1)) ((mass+1)/(divisor+1)) else 0) else 0)=
        electionUEEProperCyclePhiPowerCoefficient (index.val+1) (mass+1)+
          (if index.val=0 then electionUEEOriginalChildRationalSeries (mass+1) else 0):=by
      intro index
      by_cases first:index.val=0
      · rw [first]
        rw [election_UEE_ENTIRE_PHI_length_ONE_contribution_IS_EXACT_genuine_single_LETTER_B]
        change _=0+(if 0=0 then electionUEEOriginalChildRationalSeries (mass+1) else 0)
        rw [ite_eq_left rfl,Rat.zero_add]
      · rw [electionUEEProperCyclePhiPowerCoefficient,ite_eq_left (by omega),ite_eq_right first,Rat.add_zero]
    have all:=congrArg List.sum (List.map_congr_left (l:=(finListing (mass+1)).elements) (fun index _=>each index))
    change _=((finListing (mass+1)).elements.map _).sum
    rw [all,election_sparse_rational_ENTIRE_sum_add]
    change electionUEEOriginalChildRationalSeries (mass+1)+_= _+RatPrefixSum (mass+1) (fun index=>
      if index=0 then electionUEEOriginalChildRationalSeries (mass+1) else 0)
    rw [election_UEE_ENTIRE_RATIONAL_positive_prefix_ZERO_indicator_sum (mass+1) (Nat.zero_lt_succ _),Rat.add_comm]
    rfl

/-- The ALL-order original NONEMPTY unrooted count is now the COMPLETE
phi-weighted inverse-log power expansion minus the genuine incidence.
This statement follows through original graph classes at every population. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_complete_PHI_inverse_LOG_POWER_expansion_minus_INCIDENCE
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedRationalSeries mass=
      RatPrefixSum mass (fun index=>if index+1∣mass then (electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
        electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries (mass/(index+1)) else 0)-
          rationalSeriesProduct electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries mass := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_complete_PHI_B_POWER_minus_INCIDENCE_formula,
    election_UEE_ENTIRE_original_B_plus_ENTIRE_original_PROPER_BLOCK_count_IS_complete_PHI_POWER_CYC_sum,
    election_UEE_ENTIRE_ALL_ORDER_PHI_B_POWER_length_sum_IS_complete_PHI_weighted_inverse_LOG_POWER_expansion]

def electionUEECycleLogIntegerSeries : IntegerSeries
  | 0=>0
  | n+1=>(Factorial n : Int)

def electionUEEPermutationIntegerSeries : IntegerSeries:=fun n=>(Factorial n : Int)

theorem election_UEE_ENTIRE_finite_INTEGER_sum_CONSTANT {A : Type} (items : List A) (value : Int) :
    (items.map (fun _=>value)).sum=(items.length : Int)*value := by
  induction items with
  | nil=>change (0 : Int)=0*value;rw [Int.zero_mul]
  | cons a rest ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,ih]
    omega

theorem election_UEE_ENTIRE_factorial_INTEGER_PERMUTATION_series_self_PRODUCT_IS_derivative :
    exponentialSeriesProduct electionUEEPermutationIntegerSeries electionUEEPermutationIntegerSeries=
      seriesDerivative electionUEEPermutationIntegerSeries := by
  funext degree
  have each:∀ index : Fin (degree+1),(Binomial degree index.val : Int)*(Factorial index.val : Int)*
      (Factorial (degree-index.val) : Int)=(Factorial degree : Int):=by
    intro index
    have actual:=congrArg (fun value : Nat=>(value : Int)) (binomial_factorial_identity degree index.val (by have bound:=index.isLt;omega))
    simpa only [Int.natCast_mul] using actual
  change ((List.finRange (degree+1)).map (fun index=>(Binomial degree index.val : Int)*(Factorial index.val : Int)*
    (Factorial (degree-index.val) : Int))).sum=(Factorial (degree+1) : Int)
  rw [congrArg List.sum (List.map_congr_left (fun index _=>each index)),election_UEE_ENTIRE_finite_INTEGER_sum_CONSTANT,
    List.length_finRange,Factorial,Int.natCast_mul]

/-- The integer factorial cycle series exponentiates to the permutation
series. Pascal/factorial identities and the existing exact exponential
recurrence prove the identity at EVERY coefficient. -/
theorem election_UEE_ENTIRE_actual_FACTORIAL_CYCLE_integer_LOG_EXP_IS_PERMUTATION_series :
    exponentialSeriesExp electionUEECycleLogIntegerSeries=electionUEEPermutationIntegerSeries := by
  funext degree
  induction degree using Nat.strongRecOn with
  | ind degree ih=>
    cases degree with
    | zero=>rw [exponential_series_exp_zero];rfl
    | succ degree=>
      rw [exponential_series_exp_recurrence]
      have derivative:seriesDerivative electionUEECycleLogIntegerSeries=electionUEEPermutationIntegerSeries:=rfl
      change exponentialSeriesProduct (seriesDerivative electionUEECycleLogIntegerSeries)
        (exponentialSeriesExp electionUEECycleLogIntegerSeries) degree=_
      rw [derivative]
      have truncatedProduct:=exponential_product_prefix_congr degree electionUEEPermutationIntegerSeries
        (exponentialSeriesExp electionUEECycleLogIntegerSeries) electionUEEPermutationIntegerSeries electionUEEPermutationIntegerSeries
        (fun _ _=>rfl) (fun index bound=>ih index (by omega))
      exact truncatedProduct.trans (congrFun election_UEE_ENTIRE_factorial_INTEGER_PERMUTATION_series_self_PRODUCT_IS_derivative degree)

theorem election_UEE_ENTIRE_integer_SERIES_ONE_left_PRODUCT_IS_identity (content : IntegerSeries) :
    exponentialSeriesProduct exponentialSeriesOne content=content := by
  funext degree
  rw [exponential_product_as_prefix]
  have mask:IntPrefixSum (degree+1) (fun index=>(Binomial degree index : Int)*exponentialSeriesOne index*content (degree-index))=
      IntPrefixSum (degree+1) (fun index=>if index=0 then content degree else 0):=by
    apply int_prefix_sum_congr
    intro index bound
    by_cases zero:index=0
    · rw [zero,exponentialSeriesOne,ite_eq_left rfl,binomial_zero_column,Int.natCast_one,Int.one_mul,Int.one_mul,Nat.sub_zero,ite_eq_left rfl]
    · rw [exponentialSeriesOne,ite_eq_right zero,Int.mul_zero,Int.zero_mul,ite_eq_right zero]
  rw [mask,int_prefix_sum_single (degree+1) 0 (Nat.zero_lt_succ _)]

theorem election_UEE_ENTIRE_actual_FACTORIAL_PERMUTATION_series_times_ONE_MINUS_VARIABLE_IS_ONE :
    exponentialSeriesProduct electionUEEPermutationIntegerSeries (fun n=>exponentialSeriesOne n-seriesVariable n)=exponentialSeriesOne := by
  rw [exponential_product_commutative,exponential_product_subtract_left,
    election_UEE_ENTIRE_integer_SERIES_ONE_left_PRODUCT_IS_identity,exponential_variable_product]
  funext degree
  cases degree with
  | zero=>rfl
  | succ degree=>
    change (Factorial (degree+1) : Int)-(degree+1 : Nat)*(Factorial degree : Int)=0
    rw [Factorial,Int.natCast_mul,Int.sub_self]

noncomputable def electionUEEOriginalChildFactorialIntegerSeries : IntegerSeries:=
  fun degree=>(Factorial degree : Int)*(electionUEEActualGradedChildNumber degree : Int)

theorem election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_HAS_ZERO_constant :
    electionUEEOriginalChildFactorialIntegerSeries 0=0 := by
  rw [electionUEEOriginalChildFactorialIntegerSeries,election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO,Int.natCast_zero,Int.mul_zero]

theorem election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_normalizes_TO_original_B :
    normalizeExponentialSeries electionUEEOriginalChildFactorialIntegerSeries=electionUEEOriginalChildRationalSeries := by
  funext degree
  change mkRat ((Factorial degree : Int)*(electionUEEActualGradedChildNumber degree : Int)) (Factorial degree)=
    (electionUEEActualGradedChildNumber degree : Rat)
  have cancel:=Rat.mkRat_mul_left (n:=(electionUEEActualGradedChildNumber degree : Int)) (d:=1) (factorial_nonzero degree)
  simpa only [Nat.mul_one,mk_rat_integer,Rat.intCast_natCast] using cancel

theorem election_UEE_ENTIRE_factorial_CYCLE_integer_LOG_normalizes_TO_actual_reciprocal_coefficients
    (degree : Nat) : normalizeExponentialSeries electionUEECycleLogIntegerSeries degree=
      if degree=0 then 0 else mkRat 1 degree := by
  cases degree with
  | zero=>rfl
  | succ degree=>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    change mkRat (Factorial degree : Int) (Factorial (degree+1))=mkRat 1 (degree+1)
    have cancel:=Rat.mkRat_mul_left (n:=(1 : Int)) (d:=degree+1) (factorial_nonzero degree)
    simpa only [Int.mul_one,Factorial,Nat.mul_comm] using cancel

/-- The genuine B power expansion is the normalization of the actual
factorial cycle composition, including its ZERO constant and every order. -/
theorem election_UEE_ENTIRE_actual_CYCLE_integer_composition_normalizes_TO_complete_inverse_LOG_POWER_expansion :
    normalizeExponentialSeries (exponentialSeriesCompose electionUEECycleLogIntegerSeries electionUEEOriginalChildFactorialIntegerSeries)=
      electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries := by
  rw [normalized_series_composition _ _ election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_HAS_ZERO_constant,
    election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_normalizes_TO_original_B]
  funext degree
  change RatPrefixSum (degree+1) (fun index=>normalizeExponentialSeries electionUEECycleLogIntegerSeries index*
    rationalSeriesPower electionUEEOriginalChildRationalSeries index degree)=_
  rw [election_UEE_ENTIRE_RATIONAL_prefix_sum_IS_first_term_plus_ALL_positive_terms]
  change (0 : Rat)*rationalSeriesPower electionUEEOriginalChildRationalSeries 0 degree+_= _
  rw [Rat.zero_mul,Rat.zero_add]
  apply rat_prefix_sum_congr
  intro index bound
  rw [election_UEE_ENTIRE_factorial_CYCLE_integer_LOG_normalizes_TO_actual_reciprocal_coefficients,
    ite_eq_right (Nat.succ_ne_zero _)]

noncomputable def electionUEEOriginalOneMinusChildSeries : RationalSeries:=
  fun degree=>rationalSeriesOne degree-electionUEEOriginalChildRationalSeries degree

theorem election_UEE_ENTIRE_original_ONE_MINUS_B_has_UNIT_constant :
    electionUEEOriginalOneMinusChildSeries 0=1 := by
  change (1 : Rat)-electionUEEOriginalChildRationalSeries 0=1
  rw [election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]

/-- The actual counted inverse-log power expansion has its genuine
formal meaning: its exponential is exactly 1/(1-B), at ALL coefficients. -/
theorem election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_EXP_IS_EXACT_formal_ONE_OVER_ONE_MINUS_B :
    rationalSeriesExp (electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries)=
      rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne := by
  let inner:=electionUEEOriginalChildFactorialIntegerSeries
  have zero:inner 0=0:=election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_HAS_ZERO_constant
  have inverse:=congrArg (fun content : IntegerSeries=>exponentialSeriesCompose content inner)
    election_UEE_ENTIRE_actual_FACTORIAL_PERMUTATION_series_times_ONE_MINUS_VARIABLE_IS_ONE
  rw [exponential_compose_product,exponential_compose_subtract] at inverse
  simp only [exponential_compose_one,exponential_compose_variable inner zero] at inverse
  have actualInverse:=congrArg normalizeExponentialSeries inverse
  dsimp only [inner] at actualInverse
  simp only [normalized_series_product,normalized_series_subtract,normalized_series_one,
    election_UEE_ENTIRE_genuine_B_factorial_INTEGER_lift_normalizes_TO_original_B] at actualInverse
  have exponential:=congrArg normalizeExponentialSeries
    (exponential_exp_compose electionUEECycleLogIntegerSeries inner)
  rw [election_UEE_ENTIRE_actual_FACTORIAL_CYCLE_integer_LOG_EXP_IS_PERMUTATION_series,normalized_series_exp,
    election_UEE_ENTIRE_actual_CYCLE_integer_composition_normalizes_TO_complete_inverse_LOG_POWER_expansion] at exponential
  rw [exponential] at actualInverse
  exact rational_unit_quotient_unique electionUEEOriginalOneMinusChildSeries rationalSeriesOne
    (rationalSeriesExp (electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries))
    election_UEE_ENTIRE_original_ONE_MINUS_B_has_UNIT_constant
    ((election_UEE_ENTIRE_rational_CAUCHY_product_commutes _ _).trans actualInverse)

/-- The existing formal logarithm is inverse to the existing formal
exponential on EVERY zero-constant rational series. The proof uses the
unit-product characterization and coefficient cancellation, with no
integrality or finite-prefix hypothesis. -/
theorem election_UEE_ENTIRE_arbitrary_ZERO_CONSTANT_RATIONAL_series_IS_LOG_of_its_formal_EXP
    (content : RationalSeries) (zero : content 0=0) : content=rationalSeriesLog (rationalSeriesExp content) := by
  let exponential:=rationalSeriesExp content
  have unit:exponential 0=1:=rational_exp_zero content
  have first:=rational_unit_quotient_unique exponential (rationalSeriesDerivative exponential)
    (rationalSeriesDerivative content) unit
    ((election_UEE_ENTIRE_rational_CAUCHY_product_commutes exponential (rationalSeriesDerivative content)).trans
      (rational_exp_differential content).symm)
  have second:=rational_unit_quotient_unique exponential (rationalSeriesDerivative exponential)
    (rationalSeriesDerivative (rationalSeriesLog exponential)) unit
    ((election_UEE_ENTIRE_rational_CAUCHY_product_commutes exponential (rationalSeriesDerivative (rationalSeriesLog exponential))).trans
      (rational_log_unit_differential exponential unit).symm)
  have derivatives:=first.trans second.symm
  funext degree
  cases degree with
  | zero=>rw [zero,rational_log_zero]
  | succ degree=>
    have coefficient:=congrFun derivatives degree
    have isolated:=congrArg (fun value : Rat=>mkRat 1 (degree+1)*value) coefficient
    change mkRat 1 (degree+1)*((degree+1 : Nat)*content (degree+1))=
      mkRat 1 (degree+1)*((degree+1 : Nat)*rationalSeriesLog exponential (degree+1)) at isolated
    simpa only [←Rat.mul_assoc,rational_reciprocal_nat_cancel (degree+1) (Nat.zero_lt_succ _),Rat.one_mul] using isolated

/-- The counted full power expansion is EXACTLY the established formal
logarithm of the reciprocal unit series. This discharges the mathematical
log meaning rather than assigning a logarithm name to a substitute. -/
theorem election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_expansion_IS_EXACT_formal_LOG_ONE_OVER_ONE_MINUS_B :
    electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries=
      rationalSeriesLog (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne) := by
  have actual:=election_UEE_ENTIRE_arbitrary_ZERO_CONSTANT_RATIONAL_series_IS_LOG_of_its_formal_EXP
    (electionUEEInverseLogPowerSeries electionUEEOriginalChildRationalSeries) rfl
  rw [election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_EXP_IS_EXACT_formal_ONE_OVER_ONE_MINUS_B] at actual
  exact actual

/-- The supplied helper's upper power bound may be ANY bound covering
the observed degree. Every omitted higher power coefficient is proved ZERO. -/
theorem election_UEE_ENTIRE_ZERO_CONSTANT_inverse_LOG_POWER_expansion_matches_EVERY_covering_power_LOOP_bound
    (content : RationalSeries) (zero : content 0=0) (degree bound : Nat) (covers : degree≤bound) :
    RatPrefixSum bound (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) degree)=
      electionUEEInverseLogPowerSeries content degree := by
  apply rat_prefix_sum_truncate _ degree bound covers
  intro index lower upper
  rw [rational_power_above_size content zero degree (index+1) (by omega),Rat.mul_zero]

/-- ENTIRE original nonempty unrooted graph-class count, ALL orders
including ZERO, in the manuscript's genuine CYC phi/log form with its
actual B*SEQ>=1(B) incidence term. All original graph/class maps, rotations,
fixed stocks, powers, reindexing and formal logarithm have been joined. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_genuine_complete_CYC_PHI_LOG_minus_INCIDENCE_formula
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedRationalSeries mass=
      RatPrefixSum mass (fun index=>if index+1∣mass then (electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
        rationalSeriesLog (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne) (mass/(index+1)) else 0)-
          rationalSeriesProduct electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries mass := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_complete_PHI_inverse_LOG_POWER_expansion_minus_INCIDENCE,
    election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_expansion_IS_EXACT_formal_LOG_ONE_OVER_ONE_MINUS_B]

/-- Both displayed unrooted factors are the genuine original class
series: the complete phi/log CYC term and B times B/(1-B), at EVERY order.
The original graph domain and zero-population boundary are retained. -/
theorem election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_displayed_PHI_LOG_minus_B_times_B_OVER_ONE_MINUS_B
    (mass : Nat) : electionUEEOriginalNonemptyUnrootedRationalSeries mass=
      RatPrefixSum mass (fun index=>if index+1∣mass then (electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
        rationalSeriesLog (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne) (mass/(index+1)) else 0)-
          rationalSeriesProduct electionUEEOriginalChildRationalSeries
            (rationalSeriesProduct electionUEEOriginalChildRationalSeries
              (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne)) mass := by
  rw [election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_genuine_complete_CYC_PHI_LOG_minus_INCIDENCE_formula,
    election_UEE_ENTIRE_original_BRANCH_series_IS_literal_B_TIMES_ONE_over_ONE_MINUS_B]
  rfl

end

section
open Classical

/-- Literal nested mul row: both zero skips, the ACTUAL min(len(b),
N+1-i) bound and additive writes, including the constant child column. -/
def electionUEEActualSourceMulRow (bound i : Nat) (value : Rat) (second stored : RationalPolynomial) : RationalPolynomial:=
  if value=0 then stored else
    (List.range (min second.length (bound+1-i))).foldl (fun out j=>
      if rationalPolynomialRead second j=0 then out else
        rationalPolynomialAddAt out (i+j) (value*rationalPolynomialRead second j)) stored

/-- The actual enumerate(a) loop and fresh N+1 zero output. zipIdx
stores (value,index), which is the same Python enumeration coordinate. -/
def electionUEEActualSourceMul (bound : Nat) (first second : RationalPolynomial) : RationalPolynomial:=
  first.zipIdx.foldl (fun stored entry=>electionUEEActualSourceMulRow bound entry.snd entry.fst second stored)
    (rationalPolynomialZero bound)

theorem election_UEE_ENTIRE_actual_VECTOR_ENUMERATION_retains_EVERY_index_and_value (values : RationalPolynomial) :
    values.zipIdx=(List.range values.length).map (fun i=>(rationalPolynomialRead values i,i)) := by
  apply List.ext_getElem (by simp)
  intro i first second
  have bounded:i<values.length:=by simpa only [List.length_zipIdx] using first
  simp only [List.getElem_zipIdx,List.getElem_map,List.getElem_range,Nat.zero_add]
  have value:rationalPolynomialRead values i=values[i]:=by
    simp only [rationalPolynomialRead,List.getD,List.getElem?_eq_getElem bounded,Option.getD_some]
  rw [value]

/-- Each skipped write has exactly zero increment on the SAME stored
vector; no whole-graph or zero-constant assumption is used. -/
theorem election_UEE_ENTIRE_actual_MUL_ROW_two_ZERO_SKIPS_preserve_exact_ALL_slot_accumulation
    (bound i : Nat) (value : Rat) (second stored : RationalPolynomial) :
    electionUEEActualSourceMulRow bound i value second stored=
      rationalPolynomialAccumulate (List.range (min second.length (bound+1-i))) (fun j=>i+j)
        (fun j=>value*rationalPolynomialRead second j) stored := by
  unfold electionUEEActualSourceMulRow
  by_cases zero:value=0
  · rw [ite_eq_left zero]
    simp only [zero,Rat.zero_mul,rational_polynomial_accumulate_zero]
  · rw [ite_eq_right zero]
    unfold rationalPolynomialAccumulate
    have same:(fun out j=>if rationalPolynomialRead second j=0 then out else
        rationalPolynomialAddAt out (i+j) (value*rationalPolynomialRead second j))=
      (fun out j=>rationalPolynomialAddAt out (i+j) (value*rationalPolynomialRead second j)):=by
      funext out j
      by_cases empty:rationalPolynomialRead second j=0
      · simp only [empty,ite_true,Rat.mul_zero,rational_polynomial_add_zero]
      · rw [ite_eq_right empty]
    rw [same]

def electionUEEActualSourceMulPairs (bound : Nat) (first second : RationalPolynomial) : List (Nat×Nat):=
  (List.range first.length).flatMap (fun i=>(List.range (min second.length (bound+1-i))).map (fun j=>(i,j)))

theorem election_UEE_ENTIRE_actual_MUL_WHOLE_enumeration_and_min_cut_IS_ALL_actual_pair_accumulation
    (bound : Nat) (first second : RationalPolynomial) :
    electionUEEActualSourceMul bound first second=
      rationalPolynomialAccumulate (electionUEEActualSourceMulPairs bound first second)
        (fun pair=>pair.fst+pair.snd) (fun pair=>rationalPolynomialRead first pair.fst*rationalPolynomialRead second pair.snd)
        (rationalPolynomialZero bound) := by
  unfold electionUEEActualSourceMul
  rw [election_UEE_ENTIRE_actual_VECTOR_ENUMERATION_retains_EVERY_index_and_value,List.foldl_map]
  unfold electionUEEActualSourceMulPairs rationalPolynomialAccumulate
  rw [List.foldl_flatMap]
  congr 1
  funext stored i
  rw [election_UEE_ENTIRE_actual_MUL_ROW_two_ZERO_SKIPS_preserve_exact_ALL_slot_accumulation]
  simp only [rationalPolynomialAccumulate,List.foldl_map]

theorem election_UEE_ENTIRE_actual_VECTOR_READ_outside_stored_length_IS_ZERO
    (values : RationalPolynomial) (i : Nat) (outside : values.length≤i) : rationalPolynomialRead values i=0 := by
  simp only [rationalPolynomialRead,List.getD,List.getElem?_eq_none outside,Option.getD_none]

/-- The min-length row counts the ENTIRE retained output coordinate,
including j=0 and arbitrary short/long independent operand vectors. -/
theorem election_UEE_ENTIRE_actual_MUL_inner_MIN_cut_retains_EXACT_CAUCHY_coordinate
    (bound degree i : Nat) (within : degree≤bound) (value : Rat) (second : RationalPolynomial) :
    ((List.range (min second.length (bound+1-i))).map
      (fun j=>if degree=i+j then value*rationalPolynomialRead second j else 0)).sum=
      if i≤degree then value*rationalPolynomialRead second (degree-i) else 0 := by
  by_cases before:i≤degree
  · rw [ite_eq_left before]
    by_cases stored:degree-i<second.length
    · have cut:degree-i<min second.length (bound+1-i):=Nat.lt_min.mpr ⟨stored,by omega⟩
      have each:∀ j∈List.range (min second.length (bound+1-i)),
          (if degree=i+j then value*rationalPolynomialRead second j else 0)=
            (if degree-i=j then value*rationalPolynomialRead second (degree-i) else 0):=by
        intro j member
        by_cases same:degree=i+j
        · have index:degree-i=j:=by omega
          rw [ite_eq_left same,ite_eq_left index,index]
        · rw [ite_eq_right same,ite_eq_right (by omega)]
      rw [List.map_congr_left each]
      exact rational_range_single _ _ cut _
    · rw [election_UEE_ENTIRE_actual_VECTOR_READ_outside_stored_length_IS_ZERO second (degree-i) (by omega),Rat.mul_zero]
      apply election_sparse_rational_ENTIRE_sum_zero
      intro j member
      have boundJ:=List.mem_range.mp member
      exact ite_eq_right (by have small:=Nat.lt_of_lt_of_le boundJ (Nat.min_le_left _ _);omega)
  · rw [ite_eq_right before]
    apply election_sparse_rational_ENTIRE_sum_zero
    intro j member
    exact ite_eq_right (by omega)

theorem election_UEE_ENTIRE_actual_MUL_outer_ENUMERATION_retains_EXACT_full_CAUCHY_sum
    (degree : Nat) (first second : RationalPolynomial) :
    ((List.range first.length).map (fun i=>if i≤degree then
      rationalPolynomialRead first i*rationalPolynomialRead second (degree-i) else 0)).sum=
      rationalSeriesProduct (rationalPolynomialRead first) (rationalPolynomialRead second) degree := by
  rw [rational_range_fin_sum]
  change RatPrefixSum first.length (fun i=>if i≤degree then rationalPolynomialRead first i*rationalPolynomialRead second (degree-i) else 0)=
    RatPrefixSum (degree+1) (fun i=>rationalPolynomialRead first i*rationalPolynomialRead second (degree-i))
  by_cases short:first.length≤degree+1
  · have truncate:=rat_prefix_sum_truncate (fun i=>rationalPolynomialRead first i*rationalPolynomialRead second (degree-i))
      first.length (degree+1) short (by
        intro i outside bound
        rw [election_UEE_ENTIRE_actual_VECTOR_READ_outside_stored_length_IS_ZERO first i outside,Rat.zero_mul])
    rw [truncate]
    apply rat_prefix_sum_congr
    intro i within
    exact ite_eq_left (by omega)
  · have truncate:=rat_prefix_sum_truncate (fun i=>if i≤degree then
        rationalPolynomialRead first i*rationalPolynomialRead second (degree-i) else 0)
      (degree+1) first.length (by omega) (by
        intro i outside bound
        exact ite_eq_right (by omega))
    rw [truncate]
    apply rat_prefix_sum_congr
    intro i within
    exact ite_eq_left (by omega)

/-- Literal mul has N+1 outputs for arbitrary independent operands,
and EVERY retained coordinate is the exact zero-extended Cauchy product. -/
theorem election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_length_and_EVERY_CAUCHY_coordinate
    (bound : Nat) (first second : RationalPolynomial) :
    (electionUEEActualSourceMul bound first second).length=bound+1 ∧
      ∀ degree,degree≤bound→rationalPolynomialRead (electionUEEActualSourceMul bound first second) degree=
        rationalSeriesProduct (rationalPolynomialRead first) (rationalPolynomialRead second) degree := by
  rw [election_UEE_ENTIRE_actual_MUL_WHOLE_enumeration_and_min_cut_IS_ALL_actual_pair_accumulation]
  constructor
  · rw [rational_polynomial_accumulate_length]
    exact (rational_polynomial_zero_models bound).1
  · intro degree within
    rw [rational_polynomial_accumulate_read _ _ _ _ _ (by rw [(rational_polynomial_zero_models bound).1];omega),
      (rational_polynomial_zero_models bound).2 degree within,Rat.zero_add]
    unfold electionUEEActualSourceMulPairs
    rw [List.map_flatMap,rational_sum_flat_map]
    simp only [List.map_map,Function.comp_def]
    have each:∀ i∈List.range first.length,
        ((List.range (min second.length (bound+1-i))).map (fun j=>if degree=i+j then
          rationalPolynomialRead first i*rationalPolynomialRead second j else 0)).sum=
        if i≤degree then rationalPolynomialRead first i*rationalPolynomialRead second (degree-i) else 0:=
      fun i _=>election_UEE_ENTIRE_actual_MUL_inner_MIN_cut_retains_EXACT_CAUCHY_coordinate bound degree i within _ second
    rw [List.map_congr_left each]
    exact election_UEE_ENTIRE_actual_MUL_outer_ENUMERATION_retains_EXACT_full_CAUCHY_sum degree first second

theorem election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_models_ALL_order_CAUCHY_product
    (bound : Nat) (first second : RationalPolynomial) (left right : RationalSeries)
    (firstModel : RationalPolynomialModels bound first left) (secondModel : RationalPolynomialModels bound second right) :
    RationalPolynomialModels bound (electionUEEActualSourceMul bound first second) (rationalSeriesProduct left right) := by
  have actual:=election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_length_and_EVERY_CAUCHY_coordinate bound first second
  refine ⟨actual.1,fun degree within=>(actual.2 degree within).trans ?_⟩
  exact rational_product_prefix_congr degree _ _ _ _ (fun i small=>firstModel.2 i (by omega))
    (fun i small=>secondModel.2 i (by omega))

/-- A literal source assignment changes exactly its written cell. -/
theorem election_UEE_ENTIRE_actual_VECTOR_assignment_retains_ALL_other_coordinates
    (stored : RationalPolynomial) (target degree : Nat) (value : Rat) (within : degree<stored.length) :
    rationalPolynomialRead (stored.set target value) degree=
      if degree=target then value else rationalPolynomialRead stored degree := by
  unfold rationalPolynomialRead
  rw [←List.getElem_eq_getD (h:=by simpa only [List.length_set] using within),
    ←List.getElem_eq_getD (h:=within),List.getElem_set]
  by_cases same:degree=target
  · simp only [same,ite_true]
  · simp only [same,Ne.symm same,ite_false]

/-- The actual inv1minus row: all i=1..k products read the previous
stored vector, then out[k] is assigned their complete exact sum. -/
def electionUEEActualSourceInvStep (coefficients stored : RationalPolynomial) (step : Nat) : RationalPolynomial:=
  stored.set (step+1) (((List.range (step+1)).map (fun index=>rationalPolynomialRead coefficients (index+1)*
    rationalPolynomialRead stored ((step+1)-(index+1)))).sum)

def electionUEEActualSourceInvRun (bound : Nat) (coefficients : RationalPolynomial) : Nat→RationalPolynomial
  | 0=>(rationalPolynomialZero bound).set 0 1
  | step+1=>electionUEEActualSourceInvStep coefficients (electionUEEActualSourceInvRun bound coefficients step) step

def electionUEEActualSourceInv (bound : Nat) (coefficients : RationalPolynomial) : RationalPolynomial:=
  (List.range bound).foldl (fun stored step=>electionUEEActualSourceInvStep coefficients stored step)
    ((rationalPolynomialZero bound).set 0 1)

theorem election_UEE_ENTIRE_actual_INV_partial_RUN_IS_same_literal_positive_range_FOLD
    (bound : Nat) (coefficients : RationalPolynomial) (steps : Nat) :
    electionUEEActualSourceInvRun bound coefficients steps=
      (List.range steps).foldl (fun stored step=>electionUEEActualSourceInvStep coefficients stored step)
        ((rationalPolynomialZero bound).set 0 1) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [List.range_succ,List.foldl_append]
    change electionUEEActualSourceInvStep coefficients (electionUEEActualSourceInvRun bound coefficients steps) steps=
      electionUEEActualSourceInvStep coefficients ((List.range steps).foldl _ _) steps
    rw [ih]

def electionUEEActualSourceInverseSeries (content : RationalSeries) : RationalSeries:=
  rationalUnitQuotient (fun degree=>rationalSeriesOne degree-content degree) rationalSeriesOne

theorem election_UEE_ENTIRE_actual_INV_series_ZERO_coefficient_IS_ONE (content : RationalSeries) :
    electionUEEActualSourceInverseSeries content 0=1 := by
  rw [electionUEEActualSourceInverseSeries,rationalUnitQuotient,rationalSeriesOne,ite_eq_left rfl]

theorem election_UEE_ENTIRE_finite_RATIONAL_sum_of_NEGATIVES_IS_NEGATIVE_sum (values : List Rat) :
    (values.map (fun value=>-value)).sum= -values.sum := by
  induction values with
  | nil=>exact Rat.neg_zero.symm
  | cons value rest ih=>simp only [List.map_cons,List.sum_cons,ih,Rat.neg_add]

/-- Exact positive-row reciprocal recurrence; the loop reads no b[0].
The whole caller later supplies the genuine zero-constant shifted B vector. -/
theorem election_UEE_ENTIRE_actual_INV_series_positive_ROW_IS_literal_complete_SOURCE_sum
    (content : RationalSeries) (step : Nat) : electionUEEActualSourceInverseSeries content (step+1)=
      RatPrefixSum (step+1) (fun index=>content (index+1)*electionUEEActualSourceInverseSeries content (step-index)) := by
  rw [electionUEEActualSourceInverseSeries,rationalUnitQuotient]
  change (0 : Rat)-((List.finRange (step+1)).map (fun index=>
    (0-content (index.val+1))*electionUEEActualSourceInverseSeries content (step-index.val))).sum=_
  have negative:((List.finRange (step+1)).map (fun index=>
      (0-content (index.val+1))*electionUEEActualSourceInverseSeries content (step-index.val))).sum=
    -((List.finRange (step+1)).map (fun index=>content (index.val+1)*electionUEEActualSourceInverseSeries content (step-index.val))).sum:=by
    simp only [Rat.sub_eq_add_neg,Rat.zero_add,Rat.neg_mul]
    have total:=election_UEE_ENTIRE_finite_RATIONAL_sum_of_NEGATIVES_IS_NEGATIVE_sum
      ((List.finRange (step+1)).map (fun index=>content (index.val+1)*electionUEEActualSourceInverseSeries content (step-index.val)))
    simpa only [List.map_map,Function.comp_def] using total
  rw [negative,Rat.sub_eq_add_neg,Rat.zero_add,Rat.neg_neg]
  rfl

/-- EVERY partial literal inverse loop has the exact computed prefix
and untouched zero suffix, on the original N+1 physical output cells. -/
theorem election_UEE_ENTIRE_actual_INV_EVERY_partial_SOURCE_LOOP_models_exact_inverse_PREFIX_and_ZERO_suffix
    (bound : Nat) (coefficients : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound coefficients content) (steps : Nat) (within : steps≤bound) :
    RationalPolynomialModels bound (electionUEEActualSourceInvRun bound coefficients steps)
      (fun degree=>if degree≤steps then electionUEEActualSourceInverseSeries content degree else 0) := by
  induction steps with
  | zero=>
    have initial:(rationalPolynomialZero bound).set 0 1=rationalPolynomialOne bound:=by
      simp [rationalPolynomialZero,rationalPolynomialOne,List.replicate_succ]
    rw [electionUEEActualSourceInvRun,initial]
    refine ⟨(rational_polynomial_one_models bound).1,fun degree covered=>?_⟩
    rw [(rational_polynomial_one_models bound).2 degree covered]
    dsimp only
    by_cases zero:degree=0
    · rw [zero,ite_eq_left (Nat.le_refl 0)]
      rw [election_UEE_ENTIRE_actual_INV_series_ZERO_coefficient_IS_ONE]
      rfl
    · change (if degree=0 then (1 : Rat) else 0)=_
      rw [ite_eq_right zero,ite_eq_right (by omega)]
  | succ steps ih=>
    have previous:=ih (by omega)
    have value:(((List.range (steps+1)).map (fun index=>rationalPolynomialRead coefficients (index+1)*
        rationalPolynomialRead (electionUEEActualSourceInvRun bound coefficients steps) ((steps+1)-(index+1)))).sum)=
        electionUEEActualSourceInverseSeries content (steps+1):=by
      rw [rational_range_fin_sum, election_UEE_ENTIRE_actual_INV_series_positive_ROW_IS_literal_complete_SOURCE_sum]
      change RatPrefixSum (steps+1) (fun index=>rationalPolynomialRead coefficients (index+1)*
        rationalPolynomialRead (electionUEEActualSourceInvRun bound coefficients steps) ((steps+1)-(index+1)))=_
      apply rat_prefix_sum_congr
      intro index boundIndex
      rw [input.2 (index+1) (by omega),Nat.add_sub_add_right,
        previous.2 (steps-index) (by omega)]
      dsimp only
      rw [ite_eq_left (by omega)]
    constructor
    · change (electionUEEActualSourceInvStep coefficients (electionUEEActualSourceInvRun bound coefficients steps) steps).length=bound+1
      rw [electionUEEActualSourceInvStep,List.length_set]
      exact previous.1
    · intro degree covered
      change rationalPolynomialRead (electionUEEActualSourceInvStep coefficients (electionUEEActualSourceInvRun bound coefficients steps) steps) degree=_
      rw [electionUEEActualSourceInvStep,election_UEE_ENTIRE_actual_VECTOR_assignment_retains_ALL_other_coordinates _ _ _ _
        (by rw [previous.1];omega),value]
      dsimp only
      by_cases same:degree=steps+1
      · rw [ite_eq_left same,ite_eq_left (by omega),same]
      · rw [ite_eq_right same,previous.2 degree covered]
        dsimp only
        by_cases smaller:degree≤steps
        · rw [ite_eq_left smaller,ite_eq_left (by omega)]
        · rw [ite_eq_right smaller,ite_eq_right (by omega)]

/-- The complete actual inv1minus vector, retaining initialization,
every partial recurrence, all assignments and every original output cell. -/
theorem election_UEE_ENTIRE_actual_INV_WHOLE_VECTOR_models_exact_complete_UNIT_QUOTIENT
    (bound : Nat) (coefficients : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound coefficients content) :
    RationalPolynomialModels bound (electionUEEActualSourceInv bound coefficients) (electionUEEActualSourceInverseSeries content) := by
  have actual:=election_UEE_ENTIRE_actual_INV_EVERY_partial_SOURCE_LOOP_models_exact_inverse_PREFIX_and_ZERO_suffix bound coefficients content input bound (Nat.le_refl _)
  change RationalPolynomialModels bound
    ((List.range bound).foldl (fun stored step=>electionUEEActualSourceInvStep coefficients stored step) ((rationalPolynomialZero bound).set 0 1)) _
  rw [←election_UEE_ENTIRE_actual_INV_partial_RUN_IS_same_literal_positive_range_FOLD]
  exact ⟨actual.1,fun degree within=>(actual.2 degree within).trans (ite_eq_left within)⟩

/-- Literal B=[zero]+A[:N], retaining the source's actual output width. -/
def electionUEEActualSourceShift (bound : Nat) (rooted : RationalPolynomial) : RationalPolynomial:=
  0::rooted.take bound

def electionUEEActualSourceSeq (bound : Nat) (rooted : RationalPolynomial) : RationalPolynomial:=
  let child:=electionUEEActualSourceShift bound rooted
  electionUEEActualSourceMul bound child (electionUEEActualSourceInv bound child)

theorem election_UEE_ENTIRE_actual_SHIFT_VECTOR_from_EVERY_current_A_models_exact_x_TIMES_A
    (bound : Nat) (stored : RationalPolynomial) (rooted : RationalSeries)
    (input : RationalPolynomialModels bound stored rooted) :
    RationalPolynomialModels bound (electionUEEActualSourceShift bound stored) (rationalSeriesShift rooted) := by
  constructor
  · simp only [electionUEEActualSourceShift,List.length_cons,List.length_take,input.1]
    omega
  · intro degree within
    cases degree with
    | zero=>rfl
    | succ degree=>
      change (stored.take bound).getD degree 0=rooted degree
      have sourceBound:degree<stored.length:=by rw [input.1];omega
      have takeBound:degree<(stored.take bound).length:=by rw [List.length_take,input.1];omega
      rw [←List.getElem_eq_getD (h:=takeBound),List.getElem_take]
      exact (List.getElem_eq_getD 0).trans (input.2 degree (by omega))

/-- The whole actual sequence caller is correct for EVERY current A
series, before any fixed-point stabilization is assumed. All literal
shift/mul/inverse vectors and their physical N+1 slots have been joined. -/
theorem election_UEE_ENTIRE_actual_SHIFT_MUL_INV_SEQUENCE_caller_models_complete_BRANCH_operator_of_EVERY_current_A
    (bound : Nat) (stored : RationalPolynomial) (rooted : RationalSeries)
    (input : RationalPolynomialModels bound stored rooted) :
    RationalPolynomialModels bound (electionUEEActualSourceSeq bound stored) (electionUEERootedBranchOperator rooted) := by
  have child:=election_UEE_ENTIRE_actual_SHIFT_VECTOR_from_EVERY_current_A_models_exact_x_TIMES_A bound stored rooted input
  have inverse:=election_UEE_ENTIRE_actual_INV_WHOLE_VECTOR_models_exact_complete_UNIT_QUOTIENT bound
    (electionUEEActualSourceShift bound stored) (rationalSeriesShift rooted) child
  have actual:=election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_models_ALL_order_CAUCHY_product bound
    (electionUEEActualSourceShift bound stored) (electionUEEActualSourceInv bound (electionUEEActualSourceShift bound stored))
    (rationalSeriesShift rooted) (electionUEEActualSourceInverseSeries (rationalSeriesShift rooted)) child inverse
  change RationalPolynomialModels bound (electionUEEActualSourceSeq bound stored)
    (rationalSeriesProduct (rationalSeriesShift rooted)
      (rationalUnitQuotient (fun degree=>rationalSeriesOne degree-rationalSeriesShift rooted degree) rationalSeriesOne)) at actual
  rw [←election_UEE_ENTIRE_rooted_one_minus_SHIFT_denominator_IS_literal_ONE_MINUS_xA rooted] at actual
  exact actual

/-- Specializing to genuine original rooted counts yields the actual
original S=SEQ>=1(B) vector, at EVERY order and with no grammar hypothesis. -/
theorem election_UEE_ENTIRE_actual_SEQUENCE_caller_on_genuine_original_A_models_ENTIRE_original_BRANCH_counts
    (bound : Nat) (stored : RationalPolynomial)
    (input : RationalPolynomialModels bound stored electionUEEOriginalRootedRationalSeries) :
    RationalPolynomialModels bound (electionUEEActualSourceSeq bound stored) electionUEEOriginalBranchRationalSeries := by
  have actual:=election_UEE_ENTIRE_actual_SHIFT_MUL_INV_SEQUENCE_caller_models_complete_BRANCH_operator_of_EVERY_current_A
    bound stored electionUEEOriginalRootedRationalSeries input
  rw [←election_UEE_ENTIRE_original_BRANCH_rational_series_IS_genuine_xA_over_ONE_MINUS_xA] at actual
  exact actual

theorem election_UEE_ENTIRE_exact_VECTOR_MODEL_IS_ENTIRE_original_coefficient_VECTOR
    (bound : Nat) (stored : RationalPolynomial) (series : RationalSeries) (model : RationalPolynomialModels bound stored series) :
    stored=rationalPolynomialOfSeries bound series := by
  have target:=rational_polynomial_of_series_models bound series
  apply List.ext_getElem
  · exact model.1.trans target.1.symm
  · intro degree left right
    rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0]
    change rationalPolynomialRead stored degree=rationalPolynomialRead (rationalPolynomialOfSeries bound series) degree
    have within:degree≤bound:=by rw [model.1] at left;omega
    exact (model.2 degree within).trans (target.2 degree within).symm

/-- ENTIRE literal seq return on original A is the exact original S
coefficient vector. This is a whole mathematical helper/caller port, not
a finite-prefix experiment or a declaration of full PROGRAM completion. -/
theorem election_UEE_ENTIRE_actual_SEQUENCE_caller_returns_EXACT_WHOLE_genuine_original_BRANCH_coefficient_VECTOR
    (bound : Nat) (stored : RationalPolynomial)
    (input : RationalPolynomialModels bound stored electionUEEOriginalRootedRationalSeries) :
    electionUEEActualSourceSeq bound stored=rationalPolynomialOfSeries bound electionUEEOriginalBranchRationalSeries :=
  election_UEE_ENTIRE_exact_VECTOR_MODEL_IS_ENTIRE_original_coefficient_VECTOR bound _ _
    (election_UEE_ENTIRE_actual_SEQUENCE_caller_on_genuine_original_A_models_ENTIRE_original_BRANCH_counts bound stored input)

/-- EVERY literal multiplication pair has genuine operand indices and
an existing output cell. Thus the total-read model masks no Python index
failure in ANY actually executed guarded row. -/
theorem election_UEE_ENTIRE_actual_MUL_EVERY_executed_pair_has_ALL_original_read_and_write_indices_IN_BOUNDS
    (bound : Nat) (first second : RationalPolynomial) (pair : Nat×Nat)
    (member : pair∈electionUEEActualSourceMulPairs bound first second) :
    pair.fst<first.length ∧ pair.snd<second.length ∧ pair.fst+pair.snd≤bound := by
  obtain ⟨i,firstIndex,row⟩:=List.mem_flatMap.mp member
  obtain ⟨j,secondIndex,same⟩:=List.mem_map.mp row
  cases same
  have firstBound:=List.mem_range.mp firstIndex
  have secondBound:=List.mem_range.mp secondIndex
  have operandBound:=Nat.lt_of_lt_of_le secondBound (Nat.min_le_left _ _)
  have outputBound:=Nat.lt_of_lt_of_le secondBound (Nat.min_le_right _ _)
  exact ⟨firstBound,operandBound,by omega⟩

/-- EVERY actual positive inverse row has valid input, previous-state
and target coordinates on the SAME N+1 source populations. -/
theorem election_UEE_ENTIRE_actual_INV_EVERY_executed_ROW_has_ALL_original_read_and_write_indices_IN_BOUNDS
    (bound : Nat) (coefficients : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound coefficients content) (step : Nat) (member : step∈List.range bound) :
    step+1<(electionUEEActualSourceInvRun bound coefficients step).length ∧
      ∀ index∈List.range (step+1),index+1<coefficients.length ∧
        (step+1)-(index+1)<(electionUEEActualSourceInvRun bound coefficients step).length := by
  have current:=election_UEE_ENTIRE_actual_INV_EVERY_partial_SOURCE_LOOP_models_exact_inverse_PREFIX_and_ZERO_suffix
    bound coefficients content input step (by have small:=List.mem_range.mp member;omega)
  have before:=List.mem_range.mp member
  rw [current.1]
  refine ⟨by omega,fun index atIndex=>?_⟩
  have small:=List.mem_range.mp atIndex
  rw [input.1]
  exact ⟨by omega,by omega⟩

theorem election_UEE_ENTIRE_actual_SHIFT_B_has_literal_ZERO_constant_for_EVERY_current_A
    (bound : Nat) (stored : RationalPolynomial) : rationalPolynomialRead (electionUEEActualSourceShift bound stored) 0=0 := rfl

/-- The inverse caller has its required unit premise DERIVED from
the actual zero-prefixed B construction, for arbitrary current A. -/
theorem election_UEE_ENTIRE_actual_SHIFT_INV_caller_models_genuine_UNIT_inverse_for_EVERY_current_A
    (bound : Nat) (stored : RationalPolynomial) (rooted : RationalSeries)
    (input : RationalPolynomialModels bound stored rooted) :
    RationalPolynomialModels bound (electionUEEActualSourceInv bound (electionUEEActualSourceShift bound stored))
      (electionUEERootedWordFactor rooted) ∧
      rationalSeriesProduct (electionUEERootedOneMinusShift rooted) (electionUEERootedWordFactor rooted)=rationalSeriesOne := by
  have actual:=election_UEE_ENTIRE_actual_INV_WHOLE_VECTOR_models_exact_complete_UNIT_QUOTIENT bound
    (electionUEEActualSourceShift bound stored) (rationalSeriesShift rooted)
    (election_UEE_ENTIRE_actual_SHIFT_VECTOR_from_EVERY_current_A_models_exact_x_TIMES_A bound stored rooted input)
  change RationalPolynomialModels bound (electionUEEActualSourceInv bound (electionUEEActualSourceShift bound stored))
    (rationalUnitQuotient (fun degree=>rationalSeriesOne degree-rationalSeriesShift rooted degree) rationalSeriesOne) at actual
  rw [←election_UEE_ENTIRE_rooted_one_minus_SHIFT_denominator_IS_literal_ONE_MINUS_xA rooted] at actual
  exact ⟨actual,rational_unit_quotient_product (electionUEERootedOneMinusShift rooted) rationalSeriesOne rfl⟩

end


section
open Classical

/-- Ordinary substitution x -> x^period, on every coefficient. -/
def electionUEEAdamsSeries (period : Nat) (content : RationalSeries) : RationalSeries:=
  fun degree=>if period∣degree then content (degree/period) else 0

/-- Every multiple in the full coefficient interval has exactly one
independent quotient index, including the constant index. -/
def electionUEEAdamsCoefficientIndexLabels (period degree : Nat) (positive : 0<period) :
    LabelIso (Fin (degree/period+1)) {i : Fin (degree+1)//period∣i.val} where
  forward i:=⟨⟨period*i.val,by
    have bound:=Nat.mul_le_mul_left period (show i.val≤degree/period by omega)
    have total:=Nat.mul_div_le degree period
    omega⟩,⟨i.val,rfl⟩⟩
  backward i:=⟨i.val.val/period,by
    have bound:=Nat.div_le_div_right (show i.val.val≤degree by omega) (c:=period)
    omega⟩
  left_inverse i:=Fin.ext (Nat.mul_div_cancel_left i.val positive)
  right_inverse i:=Subtype.ext (Fin.ext ((Nat.mul_comm _ _).trans (Nat.div_mul_cancel i.property)))

theorem election_UEE_ENTIRE_ADAMS_full_multiple_coefficient_SUM_retains_ALL_quotient_indices
    (period degree : Nat) (positive : 0<period) (weight : Nat→Rat) :
    RatPrefixSum (degree+1) (fun i=>if period∣i then weight (i/period) else 0)=
      RatPrefixSum (degree/period+1) weight := by
  let selected:=subtypeListing (finListing (degree+1)) (fun i : Fin (degree+1)=>period∣i.val)
  let iso:=electionUEEAdamsCoefficientIndexLabels period degree positive
  have all:=weighted_subtype_sum_rational (finListing (degree+1))
    (fun i=>period∣i.val) (fun i=>weight (i.val/period))
  have relabel:=weighted_sum_relabel_rational (finListing (degree/period+1)) selected iso
    (fun i=>weight i.val) (fun i=>weight (i.val.val/period)) (fun i=>by
      change weight i.val=weight (period*i.val/period)
      rw [Nat.mul_div_cancel_left _ positive])
  exact all.symm.trans relabel.symm

/-- Cauchy multiplication commutes with positive substitution. Both the
divisible and absent coefficient cases are derived from all summands. -/
theorem election_UEE_ENTIRE_ADAMS_commutes_with_COMPLETE_CAUCHY_PRODUCT
    (period : Nat) (positive : 0<period) (first second : RationalSeries) :
    rationalSeriesProduct (electionUEEAdamsSeries period first) (electionUEEAdamsSeries period second)=
      electionUEEAdamsSeries period (rationalSeriesProduct first second) := by
  funext degree
  by_cases divides:period∣degree
  · change RatPrefixSum (degree+1) (fun i=>
        (if period∣i then first (i/period) else 0)*
        (if period∣degree-i then second ((degree-i)/period) else 0))=
      (if period∣degree then rationalSeriesProduct first second (degree/period) else 0)
    rw [ite_eq_left divides]
    have each:∀ i<degree+1,
        (if period∣i then first (i/period) else 0)*
          (if period∣degree-i then second ((degree-i)/period) else 0)=
        if period∣i then first (i/period)*second (degree/period-i/period) else 0:=by
      intro i within
      by_cases selected:period∣i
      · rw [ite_eq_left selected,ite_eq_left selected,ite_eq_left (Nat.dvd_sub divides selected)]
        have value:period*(i/period)=i:=(Nat.mul_comm _ _).trans (Nat.div_mul_cancel selected)
        have divided:=Nat.sub_mul_div_of_le degree period (i/period) (by rw [value];omega)
        rw [value] at divided
        rw [divided]
      · rw [ite_eq_right selected,ite_eq_right selected,Rat.zero_mul]
    rw [rat_prefix_sum_congr _ _ _ each]
    exact election_UEE_ENTIRE_ADAMS_full_multiple_coefficient_SUM_retains_ALL_quotient_indices period degree positive
      (fun quotient=>first quotient*second (degree/period-quotient))
  · change RatPrefixSum (degree+1) (fun i=>
        (if period∣i then first (i/period) else 0)*
        (if period∣degree-i then second ((degree-i)/period) else 0))=
      (if period∣degree then rationalSeriesProduct first second (degree/period) else 0)
    rw [ite_eq_right divides]
    apply election_sparse_rational_ENTIRE_sum_zero
    intro i member
    change (if period∣i.val then first (i.val/period) else 0)*
      (if period∣degree-i.val then second ((degree-i.val)/period) else 0)=0
    by_cases selected:period∣i.val
    · have absent:¬period∣degree-i.val:=by
        intro other
        have both:=Nat.dvd_add selected other
        rw [Nat.add_sub_of_le (show i.val≤degree by omega)] at both
        exact divides both
      rw [ite_eq_left selected,ite_eq_right absent,Rat.mul_zero]
    · rw [ite_eq_right selected,Rat.zero_mul]

theorem election_UEE_ENTIRE_ADAMS_of_constant_ONE_IS_ONE
    (period : Nat) (_positive : 0<period) : electionUEEAdamsSeries period rationalSeriesOne=rationalSeriesOne := by
  funext degree
  by_cases zero:degree=0
  · subst degree
    simp only [electionUEEAdamsSeries,Nat.dvd_zero,Nat.zero_div,ite_true]
  · change (if period∣degree then (if degree/period=0 then (1 : Rat) else 0) else 0)=
      (if degree=0 then (1 : Rat) else 0)
    rw [ite_eq_right zero]
    by_cases divides:period∣degree
    · rw [ite_eq_left divides,ite_eq_right (by
        intro quotient
        have recovered:=Nat.div_mul_cancel divides
        rw [quotient,Nat.zero_mul] at recovered
        exact zero recovered.symm)]
    · rw [ite_eq_right divides]

theorem election_UEE_ENTIRE_ADAMS_commutes_with_EVERY_complete_POWER
    (period : Nat) (positive : 0<period) (content : RationalSeries) (power : Nat) :
    rationalSeriesPower (electionUEEAdamsSeries period content) power=
      electionUEEAdamsSeries period (rationalSeriesPower content power) := by
  induction power with
  | zero=>exact (election_UEE_ENTIRE_ADAMS_of_constant_ONE_IS_ONE period positive).symm
  | succ power ih=>
    rw [rationalSeriesPower,ih,
      election_UEE_ENTIRE_ADAMS_commutes_with_COMPLETE_CAUCHY_PRODUCT period positive]
    rfl

/-- Formal power-log commutation is proved from all Cauchy powers and
the exact covering-bound theorem; it is not assumed as a source rule. -/
theorem election_UEE_ENTIRE_ADAMS_commutes_with_COMPLETE_inverse_LOG_POWER_expansion
    (period : Nat) (positive : 0<period) (content : RationalSeries) (zero : content 0=0) :
    electionUEEInverseLogPowerSeries (electionUEEAdamsSeries period content)=
      electionUEEAdamsSeries period (electionUEEInverseLogPowerSeries content) := by
  funext degree
  by_cases divides:period∣degree
  · change RatPrefixSum degree (fun index=>mkRat 1 (index+1)*
        rationalSeriesPower (electionUEEAdamsSeries period content) (index+1) degree)=
      (if period∣degree then electionUEEInverseLogPowerSeries content (degree/period) else 0)
    rw [ite_eq_left divides]
    have all:RatPrefixSum degree (fun index=>mkRat 1 (index+1)*
        rationalSeriesPower (electionUEEAdamsSeries period content) (index+1) degree)=
      RatPrefixSum degree (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) (degree/period)):=by
      apply rat_prefix_sum_congr
      intro index within
      rw [election_UEE_ENTIRE_ADAMS_commutes_with_EVERY_complete_POWER period positive]
      change _*(if period∣degree then _ else 0)=_
      rw [ite_eq_left divides]
    exact all.trans (election_UEE_ENTIRE_ZERO_CONSTANT_inverse_LOG_POWER_expansion_matches_EVERY_covering_power_LOOP_bound
      content zero (degree/period) degree (Nat.div_le_self _ _))
  · change RatPrefixSum degree (fun index=>mkRat 1 (index+1)*
        rationalSeriesPower (electionUEEAdamsSeries period content) (index+1) degree)=
      (if period∣degree then electionUEEInverseLogPowerSeries content (degree/period) else 0)
    rw [ite_eq_right divides]
    apply election_sparse_rational_ENTIRE_sum_zero
    intro index member
    change mkRat 1 (index.val+1)*rationalSeriesPower (electionUEEAdamsSeries period content) (index.val+1) degree=0
    rw [election_UEE_ENTIRE_ADAMS_commutes_with_EVERY_complete_POWER period positive]
    change _*(if period∣degree then _ else 0)=0
    rw [ite_eq_right divides,Rat.mul_zero]

/-- Literal compose_xk: its exact min-length/division bound and assignment
schedule, with an independent N+1 zero output. -/
def electionUEEActualSourceCompose (bound period : Nat) (values : RationalPolynomial) : RationalPolynomial:=
  (List.range (min values.length (bound/period+1))).foldl
    (fun stored i=>stored.set (i*period) (rationalPolynomialRead values i)) (rationalPolynomialZero bound)

def electionUEEActualSourceComposeRun (bound period : Nat) (values : RationalPolynomial) : Nat→RationalPolynomial
  | 0=>rationalPolynomialZero bound
  | steps+1=>(electionUEEActualSourceComposeRun bound period values steps).set (steps*period) (rationalPolynomialRead values steps)

theorem election_UEE_ENTIRE_actual_COMPOSE_partial_RUN_IS_same_literal_assignment_FOLD
    (bound period : Nat) (values : RationalPolynomial) (steps : Nat) :
    electionUEEActualSourceComposeRun bound period values steps=
      (List.range steps).foldl (fun stored i=>stored.set (i*period) (rationalPolynomialRead values i)) (rationalPolynomialZero bound) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [List.range_succ,List.foldl_append]
    exact congrArg (fun stored=>stored.set (steps*period) (rationalPolynomialRead values steps)) ih

/-- Every partial assignment retains exactly the already executed
multiple slots; all other slots remain their literal initialized ZERO. -/
theorem election_UEE_ENTIRE_actual_COMPOSE_EVERY_partial_LOOP_models_ALL_assigned_slots_and_ZERO_complement
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial) (steps : Nat)
    (within : steps≤min values.length (bound/period+1)) :
    RationalPolynomialModels bound (electionUEEActualSourceComposeRun bound period values steps)
      (fun degree=>if period∣degree ∧ degree/period<steps then rationalPolynomialRead values (degree/period) else 0) := by
  induction steps with
  | zero=>
    have initial:=rational_polynomial_zero_models bound
    exact ⟨initial.1,fun degree covered=>(initial.2 degree covered).trans
      (ite_eq_right (show ¬(period∣degree ∧ degree/period<0) from fun h=>Nat.not_lt_zero _ h.2)).symm⟩
  | succ steps ih=>
    have prior:=ih (by omega)
    constructor
    · change ((electionUEEActualSourceComposeRun bound period values steps).set _ _).length=bound+1
      rw [List.length_set]
      exact prior.1
    · intro degree covered
      change rationalPolynomialRead ((electionUEEActualSourceComposeRun bound period values steps).set
        (steps*period) (rationalPolynomialRead values steps)) degree=_
      rw [election_UEE_ENTIRE_actual_VECTOR_assignment_retains_ALL_other_coordinates _ _ _ _ (by rw [prior.1];omega),
        prior.2 degree covered]
      dsimp only
      by_cases same:degree=steps*period
      · rw [ite_eq_left same,same,Nat.mul_div_cancel _ positive,
          ite_eq_left ⟨⟨steps,Nat.mul_comm _ _⟩,by omega⟩]
      · rw [ite_eq_right same]
        by_cases divides:period∣degree
        · have different:degree/period≠steps:=by
            intro quotient
            have recovered:=Nat.div_mul_cancel divides
            rw [quotient] at recovered
            exact same recovered.symm
          by_cases earlier:degree/period<steps
          · rw [ite_eq_left ⟨divides,earlier⟩,ite_eq_left ⟨divides,by omega⟩]
          · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        · rw [ite_eq_right (fun h=>divides h.1),ite_eq_right (fun h=>divides h.1)]

theorem election_UEE_ENTIRE_actual_COMPOSE_WHOLE_VECTOR_models_complete_positive_ADAMS_substitution
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) :
    RationalPolynomialModels bound (electionUEEActualSourceCompose bound period values) (electionUEEAdamsSeries period content) := by
  let steps:=min values.length (bound/period+1)
  have actual:=election_UEE_ENTIRE_actual_COMPOSE_EVERY_partial_LOOP_models_ALL_assigned_slots_and_ZERO_complement
    bound period positive values steps (Nat.le_refl _)
  rw [election_UEE_ENTIRE_actual_COMPOSE_partial_RUN_IS_same_literal_assignment_FOLD] at actual
  refine ⟨actual.1,fun degree covered=>(actual.2 degree covered).trans ?_⟩
  dsimp only
  have quotient:degree/period≤bound:=Nat.le_trans (Nat.div_le_self _ _) covered
  by_cases divides:period∣degree
  · have boundQ:degree/period<steps:=by
      have other:=Nat.div_le_div_right covered (c:=period)
      dsimp only [steps]
      rw [input.1]
      omega
    rw [ite_eq_left ⟨divides,boundQ⟩,input.2 _ quotient]
    exact (ite_eq_left divides).symm
  · rw [ite_eq_right (fun h=>divides h.1)]
    exact (ite_eq_right divides).symm

theorem election_UEE_ENTIRE_actual_COMPOSE_EVERY_executed_assignment_has_original_READ_and_WRITE_IN_BOUNDS
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial) (i : Nat)
    (executed : i∈List.range (min values.length (bound/period+1))) :
    i<values.length ∧ i*period<bound+1 := by
  have chosen:=List.mem_range.mp executed
  have quotient:i≤bound/period:=by omega
  exact ⟨by omega,by have target: i*period≤bound:=(Nat.le_div_iff_mul_le positive).mp quotient;omega⟩

theorem election_UEE_ENTIRE_actual_positive_PERIOD_callers_derive_nonzero_DIVISOR
    (bound index : Nat) (executed : index∈List.range bound) : 0<index+1 ∧ index+1≤bound := by
  have within:=List.mem_range.mp executed
  omega

theorem election_UEE_ENTIRE_actual_RATIONAL_DIVISION_IS_exact_reciprocal_SCALE
    (value : Rat) (divisor : Nat) : value/(divisor : Rat)=mkRat 1 divisor*value := by
  rw [Rat.mkRat_eq_div,Rat.intCast_one,Rat.div_def,Rat.div_def,Rat.one_mul,Rat.mul_comm]

/-- Literal enumerate-and-add row, with no omitted zero entries. -/
def electionUEEActualSourceScaleRow (scalar : Rat) (values stored : RationalPolynomial) : RationalPolynomial:=
  values.zipIdx.foldl (fun out entry=>rationalPolynomialAddAt out entry.snd (scalar*entry.fst)) stored

theorem election_UEE_ENTIRE_actual_ENUMERATED_SCALE_ROW_models_EVERY_literal_additive_WRITE
    (bound : Nat) (scalar : Rat) (values stored : RationalPolynomial) (content previous : RationalSeries)
    (input : RationalPolynomialModels bound values content) (accumulator : RationalPolynomialModels bound stored previous) :
    RationalPolynomialModels bound (electionUEEActualSourceScaleRow scalar values stored)
      (fun degree=>previous degree+scalar*content degree) := by
  unfold electionUEEActualSourceScaleRow
  rw [election_UEE_ENTIRE_actual_VECTOR_ENUMERATION_retains_EVERY_index_and_value,List.foldl_map]
  change RationalPolynomialModels bound
    (rationalPolynomialAccumulate (List.range values.length) (fun i=>i)
      (fun i=>scalar*rationalPolynomialRead values i) stored) _
  constructor
  · exact (rational_polynomial_accumulate_length _ _ _ _).trans accumulator.1
  · intro degree within
    rw [rational_polynomial_accumulate_read _ _ _ _ _ (by rw [accumulator.1];omega),accumulator.2 degree within]
    have each:∀ i∈List.range values.length,
        (if degree=i then scalar*rationalPolynomialRead values i else 0)=
          (if degree=i then scalar*content degree else 0):=by
      intro i member
      by_cases same:degree=i
      · subst i
        rw [input.2 degree within]
      · rw [ite_eq_right same,ite_eq_right same]
    rw [List.map_congr_left each,rational_range_single _ _ (by rw [input.1];omega)]

/-- Literal out[i] += value/k after the freshly computed power. -/
def electionUEEActualSourceLogRow (divisor : Nat) (power stored : RationalPolynomial) : RationalPolynomial:=
  power.zipIdx.foldl (fun out entry=>rationalPolynomialAddAt out entry.snd (entry.fst/(divisor : Rat))) stored

theorem election_UEE_ENTIRE_actual_LOG_DIVISION_ROW_IS_exact_entire_ENUMERATED_SCALE_ROW
    (divisor : Nat) (power stored : RationalPolynomial) :
    electionUEEActualSourceLogRow divisor power stored=electionUEEActualSourceScaleRow (mkRat 1 divisor) power stored := by
  unfold electionUEEActualSourceLogRow electionUEEActualSourceScaleRow
  simp only [election_UEE_ENTIRE_actual_RATIONAL_DIVISION_IS_exact_reciprocal_SCALE]

def electionUEEActualSourceLogStep (bound : Nat) (values : RationalPolynomial)
    (stored : RationalPolynomial×RationalPolynomial) (step : Nat) : RationalPolynomial×RationalPolynomial:=
  let nextPower:=electionUEEActualSourceMul bound stored.fst values
  (nextPower,electionUEEActualSourceLogRow (step+1) nextPower stored.snd)

def electionUEEActualSourceLogRun (bound : Nat) (values : RationalPolynomial) : Nat→RationalPolynomial×RationalPolynomial
  | 0=>((rationalPolynomialZero bound).set 0 1,rationalPolynomialZero bound)
  | steps+1=>electionUEEActualSourceLogStep bound values (electionUEEActualSourceLogRun bound values steps) steps

def electionUEEActualSourceLog (bound : Nat) (values : RationalPolynomial) : RationalPolynomial:=
  ((List.range bound).foldl (electionUEEActualSourceLogStep bound values)
    ((rationalPolynomialZero bound).set 0 1,rationalPolynomialZero bound)).snd

theorem election_UEE_ENTIRE_actual_LOG_partial_RUN_IS_same_literal_successive_POWER_FOLD
    (bound : Nat) (values : RationalPolynomial) (steps : Nat) :
    electionUEEActualSourceLogRun bound values steps=
      (List.range steps).foldl (electionUEEActualSourceLogStep bound values)
        ((rationalPolynomialZero bound).set 0 1,rationalPolynomialZero bound) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [List.range_succ,List.foldl_append]
    exact congrArg (fun stored=>electionUEEActualSourceLogStep bound values stored steps) ih

/-- At EVERY partial loop, the first vector is the actual next Cauchy
power and the second is the complete accumulated positive-power sum.
No zero-constant or integrality assumption is needed for the finite loop. -/
theorem election_UEE_ENTIRE_actual_LOG_EVERY_partial_SOURCE_LOOP_models_BOTH_full_POWER_and_accumulation_VECTORS
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (steps : Nat) :
    RationalPolynomialModels bound (electionUEEActualSourceLogRun bound values steps).fst (rationalSeriesPower content steps) ∧
    RationalPolynomialModels bound (electionUEEActualSourceLogRun bound values steps).snd
      (fun degree=>RatPrefixSum steps (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) degree)) := by
  induction steps with
  | zero=>
    have initial:(rationalPolynomialZero bound).set 0 1=rationalPolynomialOne bound:=by
      simp only [rationalPolynomialZero,rationalPolynomialOne,List.replicate_succ,List.set_cons_zero]
    constructor
    · change RationalPolynomialModels bound ((rationalPolynomialZero bound).set 0 1) rationalSeriesOne
      rw [initial]
      exact rational_polynomial_one_models bound
    · exact rational_polynomial_zero_models bound
  | succ steps ih=>
    have power:=election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_models_ALL_order_CAUCHY_product bound
      (electionUEEActualSourceLogRun bound values steps).fst values (rationalSeriesPower content steps) content ih.1 input
    have accumulated:=election_UEE_ENTIRE_actual_ENUMERATED_SCALE_ROW_models_EVERY_literal_additive_WRITE bound (mkRat 1 (steps+1))
      (electionUEEActualSourceMul bound (electionUEEActualSourceLogRun bound values steps).fst values)
      (electionUEEActualSourceLogRun bound values steps).snd (rationalSeriesPower content (steps+1))
      (fun degree=>RatPrefixSum steps (fun index=>mkRat 1 (index+1)*rationalSeriesPower content (index+1) degree)) power ih.2
    constructor
    · exact power
    · change RationalPolynomialModels bound (electionUEEActualSourceLogRow (steps+1) _ _) _
      rw [election_UEE_ENTIRE_actual_LOG_DIVISION_ROW_IS_exact_entire_ENUMERATED_SCALE_ROW]
      exact ⟨accumulated.1,fun degree within=>(accumulated.2 degree within).trans (rat_prefix_sum_succ _ _).symm⟩

/-- The literal log helper, all N+1 slots at every bound, equals the
complete formal power-log when its caller supplies a zero constant. -/
theorem election_UEE_ENTIRE_actual_LOG_WHOLE_VECTOR_models_complete_inverse_LOG_POWER_expansion
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (zero : content 0=0) :
    RationalPolynomialModels bound (electionUEEActualSourceLog bound values) (electionUEEInverseLogPowerSeries content) := by
  have actual:=(election_UEE_ENTIRE_actual_LOG_EVERY_partial_SOURCE_LOOP_models_BOTH_full_POWER_and_accumulation_VECTORS
    bound values content input bound).2
  rw [election_UEE_ENTIRE_actual_LOG_partial_RUN_IS_same_literal_successive_POWER_FOLD] at actual
  refine ⟨actual.1,fun degree within=>(actual.2 degree within).trans ?_⟩
  exact election_UEE_ENTIRE_ZERO_CONSTANT_inverse_LOG_POWER_expansion_matches_EVERY_covering_power_LOOP_bound content zero degree bound within

/-- ENTIRE actual nested caller log1minus_inv(compose_xk(b,k)) equals
positive Adams substitution of the complete mathematical power-log. -/
theorem election_UEE_ENTIRE_actual_COMPOSE_then_LOG_caller_models_complete_ADAMS_LOG_at_EVERY_slot
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (zero : content 0=0) :
    RationalPolynomialModels bound (electionUEEActualSourceLog bound (electionUEEActualSourceCompose bound period values))
      (electionUEEAdamsSeries period (electionUEEInverseLogPowerSeries content)) := by
  have composed:=election_UEE_ENTIRE_actual_COMPOSE_WHOLE_VECTOR_models_complete_positive_ADAMS_substitution bound period positive values content input
  have constant:electionUEEAdamsSeries period content 0=0:=by simp only [electionUEEAdamsSeries,Nat.dvd_zero,ite_true,Nat.zero_div,zero]
  have actual:=election_UEE_ENTIRE_actual_LOG_WHOLE_VECTOR_models_complete_inverse_LOG_POWER_expansion bound
    (electionUEEActualSourceCompose bound period values) (electionUEEAdamsSeries period content) composed constant
  rw [election_UEE_ENTIRE_ADAMS_commutes_with_COMPLETE_inverse_LOG_POWER_expansion period positive content zero] at actual
  exact actual

/-- Specializing the literal nested caller to original B recovers the
established genuine formal log(1/(1-B)), at EVERY positive source period. -/
theorem election_UEE_ENTIRE_actual_original_B_COMPOSE_then_LOG_caller_models_genuine_complete_CYC_LOG_coefficients
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial)
    (input : RationalPolynomialModels bound values electionUEEOriginalChildRationalSeries) :
    RationalPolynomialModels bound (electionUEEActualSourceLog bound (electionUEEActualSourceCompose bound period values))
      (electionUEEAdamsSeries period (rationalSeriesLog (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne))) := by
  have actual:=election_UEE_ENTIRE_actual_COMPOSE_then_LOG_caller_models_complete_ADAMS_LOG_at_EVERY_slot
    bound period positive values electionUEEOriginalChildRationalSeries input election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO
  rw [election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_expansion_IS_EXACT_formal_LOG_ONE_OVER_ONE_MINUS_B] at actual
  exact actual

/-- The actual phi helper's full gcd loop, including its zero boundary. -/
def electionUEEActualSourcePhi (period : Nat) : Nat:=
  ((List.range period).map (fun index=>if Nat.gcd (index+1) period=1 then 1 else 0)).sum

theorem election_UEE_ENTIRE_actual_PHI_complete_GCD_LOOP_IS_genuine_rotation_order_totient
    (period : Nat) : electionUEEActualSourcePhi period=electionAVBlockPhi period := rfl

def electionUEEActualSourceCycStep (bound : Nat) (values stored : RationalPolynomial) (step : Nat) : RationalPolynomial:=
  let logged:=electionUEEActualSourceLog bound (electionUEEActualSourceCompose bound (step+1) values)
  let scale:Rat:=(electionUEEActualSourcePhi (step+1) : Rat)/(step+1 : Nat)
  electionUEEActualSourceScaleRow scale logged stored

def electionUEEActualSourceCycRun (bound : Nat) (values : RationalPolynomial) : Nat→RationalPolynomial
  | 0=>rationalPolynomialZero bound
  | steps+1=>electionUEEActualSourceCycStep bound values (electionUEEActualSourceCycRun bound values steps) steps

def electionUEEActualSourceCyc (bound : Nat) (values : RationalPolynomial) : RationalPolynomial:=
  (List.range bound).foldl (electionUEEActualSourceCycStep bound values) (rationalPolynomialZero bound)

def electionUEEActualSourceCycPartialSeries (steps : Nat) (content : RationalSeries) : RationalSeries:=
  fun degree=>RatPrefixSum steps (fun index=>
    ((electionAVBlockPhi (index+1) : Rat)/(index+1 : Nat))*
      electionUEEAdamsSeries (index+1) (electionUEEInverseLogPowerSeries content) degree)

theorem election_UEE_ENTIRE_actual_CYC_partial_RUN_IS_same_literal_ALL_positive_PERIOD_FOLD
    (bound : Nat) (values : RationalPolynomial) (steps : Nat) :
    electionUEEActualSourceCycRun bound values steps=
      (List.range steps).foldl (electionUEEActualSourceCycStep bound values) (rationalPolynomialZero bound) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [List.range_succ,List.foldl_append]
    exact congrArg (fun stored=>electionUEEActualSourceCycStep bound values stored steps) ih

/-- Every partial period loop joins the actual nested compose/log/power
execution and phi division to EVERY accumulated CYC output coordinate. -/
theorem election_UEE_ENTIRE_actual_CYC_EVERY_partial_PERIOD_LOOP_models_complete_PHI_LOG_accumulation
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (zero : content 0=0) (steps : Nat) :
    RationalPolynomialModels bound (electionUEEActualSourceCycRun bound values steps)
      (electionUEEActualSourceCycPartialSeries steps content) := by
  induction steps with
  | zero=>exact rational_polynomial_zero_models bound
  | succ steps ih=>
    have logged:=election_UEE_ENTIRE_actual_COMPOSE_then_LOG_caller_models_complete_ADAMS_LOG_at_EVERY_slot
      bound (steps+1) (Nat.zero_lt_succ _) values content input zero
    have actual:=election_UEE_ENTIRE_actual_ENUMERATED_SCALE_ROW_models_EVERY_literal_additive_WRITE bound
      ((electionAVBlockPhi (steps+1) : Rat)/(steps+1 : Nat))
      (electionUEEActualSourceLog bound (electionUEEActualSourceCompose bound (steps+1) values))
      (electionUEEActualSourceCycRun bound values steps)
      (electionUEEAdamsSeries (steps+1) (electionUEEInverseLogPowerSeries content))
      (electionUEEActualSourceCycPartialSeries steps content) logged ih
    refine ⟨actual.1,fun degree within=>(actual.2 degree within).trans ?_⟩
    exact (rat_prefix_sum_succ _ _).symm

theorem election_UEE_ENTIRE_actual_CYC_complete_PERIOD_LOOP_HAS_ZERO_terms_ABOVE_observed_degree
    (content : RationalSeries) (degree index : Nat) (above : degree≤index) :
    ((electionAVBlockPhi (index+1) : Rat)/(index+1 : Nat))*
      electionUEEAdamsSeries (index+1) (electionUEEInverseLogPowerSeries content) degree=0 := by
  by_cases zero:degree=0
  · subst degree
    change _*(if index+1∣0 then electionUEEInverseLogPowerSeries content (0/(index+1)) else 0)=0
    rw [ite_eq_left (Nat.dvd_zero _),Nat.zero_div]
    change _*(0 : Rat)=0
    exact Rat.mul_zero _
  · have absent:¬index+1∣degree:=fun divides=>by
      have small:=Nat.le_of_dvd (show 0<degree by omega) divides
      omega
    change _*(if index+1∣degree then _ else 0)=0
    rw [ite_eq_right absent,Rat.mul_zero]

theorem election_UEE_ENTIRE_actual_CYC_covering_PERIOD_bound_IS_complete_PHI_POWER_CYCLE_coefficient
    (content : RationalSeries) (degree bound : Nat) (within : degree≤bound) :
    electionUEEActualSourceCycPartialSeries bound content degree=electionUEEPhiPowerCycleCoefficient content degree := by
  rw [election_UEE_ENTIRE_ALL_ORDER_PHI_B_POWER_length_sum_IS_complete_PHI_weighted_inverse_LOG_POWER_expansion]
  change RatPrefixSum bound (fun index=>((electionAVBlockPhi (index+1) : Rat)/(index+1 : Nat))*
      electionUEEAdamsSeries (index+1) (electionUEEInverseLogPowerSeries content) degree)=_
  rw [rat_prefix_sum_truncate _ degree bound within
    (fun index lower upper=>election_UEE_ENTIRE_actual_CYC_complete_PERIOD_LOOP_HAS_ZERO_terms_ABOVE_observed_degree content degree index lower)]
  apply rat_prefix_sum_congr
  intro index covered
  rw [election_UEE_ENTIRE_actual_RATIONAL_DIVISION_IS_exact_reciprocal_SCALE]
  change (mkRat 1 (index+1)*(electionAVBlockPhi (index+1) : Rat))*
    (if index+1∣degree then electionUEEInverseLogPowerSeries content (degree/(index+1)) else 0)=_
  by_cases divides:index+1∣degree
  · rw [ite_eq_left divides,ite_eq_left divides,Rat.mul_comm (mkRat 1 (index+1)) (electionAVBlockPhi (index+1) : Rat)]
  · rw [ite_eq_right divides,ite_eq_right divides,Rat.mul_zero]

/-- ENTIRE actual CYC vector from the supplied full period/phi/compose/
successive-power/log/additive-write schedule, at all bounds and slots. -/
theorem election_UEE_ENTIRE_actual_CYC_WHOLE_VECTOR_models_complete_genuine_PHI_inverse_LOG_formula
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (zero : content 0=0) :
    RationalPolynomialModels bound (electionUEEActualSourceCyc bound values) (electionUEEPhiPowerCycleCoefficient content) := by
  have actual:=election_UEE_ENTIRE_actual_CYC_EVERY_partial_PERIOD_LOOP_models_complete_PHI_LOG_accumulation bound values content input zero bound
  rw [election_UEE_ENTIRE_actual_CYC_partial_RUN_IS_same_literal_ALL_positive_PERIOD_FOLD] at actual
  exact ⟨actual.1,fun degree within=>(actual.2 degree within).trans
    (election_UEE_ENTIRE_actual_CYC_covering_PERIOD_bound_IS_complete_PHI_POWER_CYCLE_coefficient content degree bound within)⟩

/-- The literal final rational-vector calculation, after the caller's
current A. The independent N+1 update loop is a separate proof obligation. -/
def electionUEEActualSourceUnrootedFromA (bound : Nat) (rooted : RationalPolynomial) : RationalPolynomial:=
  let child:=electionUEEActualSourceShift bound rooted
  let sequence:=electionUEEActualSourceSeq bound rooted
  let cyclic:=electionUEEActualSourceCyc bound child
  let incidence:=electionUEEActualSourceMul bound child sequence
  (List.range (bound+1)).map (fun degree=>rationalPolynomialRead cyclic degree-rationalPolynomialRead incidence degree)

/-- ALL final rational U cells are the ENTIRE original graph-class
counts, provided the preceding caller supplies the genuine A vector.
The actual composed log, complete phi loop and incidence calculation are
joined; no desired grammar or finite-prefix test replaces original counts. -/
theorem election_UEE_ENTIRE_actual_final_CYC_minus_INCIDENCE_WHOLE_VECTOR_models_ENTIRE_original_UNROOTED_GRAPH_CLASS_counts
    (bound : Nat) (rooted : RationalPolynomial)
    (input : RationalPolynomialModels bound rooted electionUEEOriginalRootedRationalSeries) :
    RationalPolynomialModels bound (electionUEEActualSourceUnrootedFromA bound rooted) electionUEEOriginalNonemptyUnrootedRationalSeries := by
  have child:=election_UEE_ENTIRE_actual_SHIFT_VECTOR_from_EVERY_current_A_models_exact_x_TIMES_A
    bound rooted electionUEEOriginalRootedRationalSeries input
  have childSeries:electionUEEOriginalChildRationalSeries=rationalSeriesShift electionUEEOriginalRootedRationalSeries:=
    election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA
  rw [←childSeries] at child
  have sequence:=election_UEE_ENTIRE_actual_SEQUENCE_caller_on_genuine_original_A_models_ENTIRE_original_BRANCH_counts bound rooted input
  have cyclic:=election_UEE_ENTIRE_actual_CYC_WHOLE_VECTOR_models_complete_genuine_PHI_inverse_LOG_formula bound
    (electionUEEActualSourceShift bound rooted) electionUEEOriginalChildRationalSeries child election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO
  have incidence:=election_UEE_ENTIRE_actual_MUL_WHOLE_VECTOR_models_ALL_order_CAUCHY_product bound
    (electionUEEActualSourceShift bound rooted) (electionUEEActualSourceSeq bound rooted)
    electionUEEOriginalChildRationalSeries electionUEEOriginalBranchRationalSeries child sequence
  constructor
  · simp only [electionUEEActualSourceUnrootedFromA,List.length_map,List.length_range]
  · intro degree within
    change ((List.range (bound+1)).map _).getD degree 0=_
    rw [←List.getElem_eq_getD (h:=by simp only [List.length_map,List.length_range];omega),List.getElem_map,List.getElem_range]
    change rationalPolynomialRead (electionUEEActualSourceCyc bound (electionUEEActualSourceShift bound rooted)) degree-
      rationalPolynomialRead (electionUEEActualSourceMul bound (electionUEEActualSourceShift bound rooted)
        (electionUEEActualSourceSeq bound rooted)) degree=_
    rw [cyclic.2 degree within,incidence.2 degree within]
    have counted:=election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_series_IS_genuine_B_plus_PROPER_BLOCK_minus_B_TIMES_S degree
    rw [election_UEE_ENTIRE_ALL_ORDER_original_PROPER_BLOCK_GRAPH_CLASS_count_IS_EXACT_complete_PHI_B_POWER_formula,fin_listing_length,
      election_UEE_ENTIRE_original_B_plus_ENTIRE_original_PROPER_BLOCK_count_IS_complete_PHI_POWER_CYC_sum] at counted
    exact counted.symm

theorem election_UEE_ENTIRE_actual_final_UNROOTED_from_genuine_A_returns_EXACT_ENTIRE_original_coefficient_VECTOR
    (bound : Nat) (rooted : RationalPolynomial)
    (input : RationalPolynomialModels bound rooted electionUEEOriginalRootedRationalSeries) :
    electionUEEActualSourceUnrootedFromA bound rooted=rationalPolynomialOfSeries bound electionUEEOriginalNonemptyUnrootedRationalSeries :=
  election_UEE_ENTIRE_exact_VECTOR_MODEL_IS_ENTIRE_original_coefficient_VECTOR bound _ _
    (election_UEE_ENTIRE_actual_final_CYC_minus_INCIDENCE_WHOLE_VECTOR_models_ENTIRE_original_UNROOTED_GRAPH_CLASS_counts bound rooted input)

/-- Every enumerate index used by the log and CYC additive rows lies in
the actual accumulator, because both genuine vectors have full N+1 width. -/
theorem election_UEE_ENTIRE_actual_LOG_and_CYC_ENUMERATED_WRITES_ALL_remain_IN_BOUNDS
    (values stored : RationalPolynomial) (sameWidth : values.length=stored.length)
    (entry : Rat×Nat) (executed : entry∈values.zipIdx) : entry.snd<stored.length := by
  rw [election_UEE_ENTIRE_actual_VECTOR_ENUMERATION_retains_EVERY_index_and_value] at executed
  obtain ⟨index,member,same⟩:=List.mem_map.mp executed
  have bounded:=List.mem_range.mp member
  rw [←same]
  change index<stored.length
  rw [←sameWidth]
  exact bounded

/-- The source's final denominator assertion follows from genuine
original class counts in EVERY final cell, after a genuine A input. -/
theorem election_UEE_ENTIRE_actual_final_UNROOTED_on_genuine_A_passes_EVERY_original_DENOMINATOR_assertion
    (bound : Nat) (rooted : RationalPolynomial)
    (input : RationalPolynomialModels bound rooted electionUEEOriginalRootedRationalSeries) :
    ∀ value∈electionUEEActualSourceUnrootedFromA bound rooted,value.den=1 := by
  intro value member
  have model:=election_UEE_ENTIRE_actual_final_CYC_minus_INCIDENCE_WHOLE_VECTOR_models_ENTIRE_original_UNROOTED_GRAPH_CLASS_counts bound rooted input
  obtain ⟨degree,within,same⟩:=List.getElem_of_mem member
  have bounded:degree≤bound:=by rw [model.1] at within;omega
  have read:rationalPolynomialRead (electionUEEActualSourceUnrootedFromA bound rooted) degree=value:=
    (List.getElem_eq_getD (h:=within) 0).symm.trans same
  have coefficient:=read.symm.trans (model.2 degree bounded)
  change value=(electionUEEOriginalNonemptyUnrootedClassNumber degree : Rat) at coefficient
  rw [coefficient,Rat.den_natCast]

/-- Python Fraction.__int__ truncates toward zero, also for negative
rationals. This literal signed division does not assume integrality. -/
def electionUEEActualSourceFractionInt (value : Rat) : Int:=
  if value.num<0 then -((-value.num)/(value.den : Int)) else value.num/(value.den : Int)

theorem election_UEE_ENTIRE_actual_FRACTION_INT_on_UNIT_DENOMINATOR_IS_exact_numerator
    (value : Rat) (integral : value.den=1) : electionUEEActualSourceFractionInt value=value.num := by
  simp only [electionUEEActualSourceFractionInt,integral,Int.natCast_one,Int.ediv_one,Int.neg_neg,ite_self]

/-- The ENTIRE literal final int conversion returns genuine original
unrooted graph-class counts on a genuine A vector, at EVERY bound.
Proving the upstream N+1 iterations supply that A is still mandatory. -/
theorem election_UEE_ENTIRE_actual_final_CYC_INCIDENCE_DENOMINATOR_INT_caller_returns_ENTIRE_original_UNROOTED_count_VECTOR
    (bound : Nat) (rooted : RationalPolynomial)
    (input : RationalPolynomialModels bound rooted electionUEEOriginalRootedRationalSeries) :
    (electionUEEActualSourceUnrootedFromA bound rooted).map electionUEEActualSourceFractionInt=
      (List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int)) := by
  have model:=election_UEE_ENTIRE_actual_final_CYC_minus_INCIDENCE_WHOLE_VECTOR_models_ENTIRE_original_UNROOTED_GRAPH_CLASS_counts bound rooted input
  have integral:=election_UEE_ENTIRE_actual_final_UNROOTED_on_genuine_A_passes_EVERY_original_DENOMINATOR_assertion bound rooted input
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,model.1]
  · intro degree first second
    have bounded:degree≤bound:=by
      simp only [List.length_map,List.length_range] at second
      omega
    simp only [List.getElem_map,List.getElem_range]
    rw [election_UEE_ENTIRE_actual_FRACTION_INT_on_UNIT_DENOMINATOR_IS_exact_numerator _ (integral _ (List.getElem_mem _))]
    have actual:=model.2 degree bounded
    change rationalPolynomialRead (electionUEEActualSourceUnrootedFromA bound rooted) degree=
      (electionUEEOriginalNonemptyUnrootedClassNumber degree : Rat) at actual
    unfold rationalPolynomialRead at actual
    rw [←List.getElem_eq_getD (h:=by rw [model.1];omega)] at actual
    exact (congrArg Rat.num actual).trans (Rat.num_natCast _)

end


section
open Classical

/-- The supplied _ser_exp body's actual length, initialization and
increasing positive-row fold. Its caller supplies a nonempty input. -/
def electionUEEActualSourceSerExp (values : RationalPolynomial) : RationalPolynomial:=
  (List.range' 1 (values.length-1)).foldl (ordinaryExpSourceStep values)
    ((List.replicate values.length (0 : Rat)).set 0 1)

/-- The existing literal _ser_exp execution theorem applies to the
supplied UEE helper at its derived actual N+1 input width. -/
theorem election_UEE_ENTIRE_actual_SER_EXP_full_length_initialization_and_positive_FOLD_IS_verified_source
    (bound : Nat) (values : RationalPolynomial) (width : values.length=bound+1) :
    electionUEEActualSourceSerExp values=ordinaryExpSource values := by
  unfold electionUEEActualSourceSerExp ordinaryExpSource
  rw [ordinary_exp_source_actual_schedule]
  have initialized:List.replicate values.length (0 : Rat)=rationalPolynomialZero (values.length-1):=by
    unfold rationalPolynomialZero
    rw [width]
    rfl
  rw [initialized]

theorem election_UEE_ENTIRE_actual_SER_EXP_WHOLE_VECTOR_models_complete_formal_EXP
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) :
    RationalPolynomialModels bound (electionUEEActualSourceSerExp values) (rationalSeriesExp content) := by
  rw [election_UEE_ENTIRE_actual_SER_EXP_full_length_initialization_and_positive_FOLD_IS_verified_source bound values input.1]
  exact ordinary_exp_source_whole_models bound values content input

/-- All literal _ser_exp reads/writes, its initial b[0], and every
division are valid on EVERY actual full-width caller input. -/
theorem election_UEE_ENTIRE_actual_SER_EXP_EVERY_executed_ROW_has_original_READ_WRITE_indices_IN_BOUNDS_and_nonzero_DIVISION
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) :
    0<values.length ∧
    ∀ n∈List.range' 1 (values.length-1),0<n ∧ n<values.length ∧
      ∀ k∈List.range' 1 n,k<values.length ∧ n-k<values.length ∧
        (ordinaryExpSourceCache bound values (n-1)).length=values.length := by
  refine ⟨by rw [input.1];omega,?_⟩
  intro n row
  have rowBound:=List.mem_range'.mp row
  have nBound:n≤bound:=by rw [input.1] at rowBound;omega
  refine ⟨by omega,by rw [input.1];omega,?_⟩
  intro k inner
  have kBound:=List.mem_range'.mp inner
  refine ⟨by rw [input.1];omega,by rw [input.1];omega,?_⟩
  exact (ordinary_exp_source_cache_models bound (n-1) values content input (by omega)).1.trans input.1.symm

/-- Literal exponent[i] += value/k for EVERY enumerated coordinate of
the actual compose_xk(seq,k) vector. -/
def electionUEEActualSourceExponentStep (bound : Nat) (values stored : RationalPolynomial) (step : Nat) : RationalPolynomial:=
  electionUEEActualSourceLogRow (step+1) (electionUEEActualSourceCompose bound (step+1) values) stored

def electionUEEActualSourceExponentRun (bound : Nat) (values : RationalPolynomial) : Nat→RationalPolynomial
  | 0=>rationalPolynomialZero bound
  | steps+1=>electionUEEActualSourceExponentStep bound values (electionUEEActualSourceExponentRun bound values steps) steps

def electionUEEActualSourceExponent (bound : Nat) (values : RationalPolynomial) : RationalPolynomial:=
  (List.range bound).foldl (electionUEEActualSourceExponentStep bound values) (rationalPolynomialZero bound)

def electionUEEActualSourceExponentPartialSeries (steps : Nat) (content : RationalSeries) : RationalSeries:=
  fun degree=>RatPrefixSum steps (fun index=>mkRat 1 (index+1)*electionUEEAdamsSeries (index+1) content degree)

theorem election_UEE_ENTIRE_actual_EXPONENT_partial_RUN_IS_same_literal_ALL_positive_PERIOD_FOLD
    (bound : Nat) (values : RationalPolynomial) (steps : Nat) :
    electionUEEActualSourceExponentRun bound values steps=
      (List.range steps).foldl (electionUEEActualSourceExponentStep bound values) (rationalPolynomialZero bound) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [List.range_succ,List.foldl_append]
    exact congrArg (fun stored=>electionUEEActualSourceExponentStep bound values stored steps) ih

/-- EVERY partial exponent period loop retains the full actual input
substitution, all division/additive writes, and every accumulated cell. -/
theorem election_UEE_ENTIRE_actual_EXPONENT_EVERY_partial_PERIOD_LOOP_models_complete_ADAMS_accumulation
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (steps : Nat) :
    RationalPolynomialModels bound (electionUEEActualSourceExponentRun bound values steps)
      (electionUEEActualSourceExponentPartialSeries steps content) := by
  induction steps with
  | zero=>exact rational_polynomial_zero_models bound
  | succ steps ih=>
    have composed:=election_UEE_ENTIRE_actual_COMPOSE_WHOLE_VECTOR_models_complete_positive_ADAMS_substitution
      bound (steps+1) (Nat.zero_lt_succ _) values content input
    have actual:=election_UEE_ENTIRE_actual_ENUMERATED_SCALE_ROW_models_EVERY_literal_additive_WRITE bound (mkRat 1 (steps+1))
      (electionUEEActualSourceCompose bound (steps+1) values) (electionUEEActualSourceExponentRun bound values steps)
      (electionUEEAdamsSeries (steps+1) content) (electionUEEActualSourceExponentPartialSeries steps content) composed ih
    change RationalPolynomialModels bound (electionUEEActualSourceLogRow (steps+1) _ _) _
    rw [election_UEE_ENTIRE_actual_LOG_DIVISION_ROW_IS_exact_entire_ENUMERATED_SCALE_ROW]
    exact ⟨actual.1,fun degree within=>(actual.2 degree within).trans (rat_prefix_sum_succ _ _).symm⟩

theorem election_UEE_ENTIRE_actual_EXPONENT_complete_PERIOD_LOOP_HAS_ZERO_terms_ABOVE_observed_degree
    (content : RationalSeries) (zero : content 0=0) (degree index : Nat) (above : degree≤index) :
    mkRat 1 (index+1)*electionUEEAdamsSeries (index+1) content degree=0 := by
  by_cases empty:degree=0
  · subst degree
    change _*(if index+1∣0 then content (0/(index+1)) else 0)=0
    rw [ite_eq_left (Nat.dvd_zero _),Nat.zero_div,zero,Rat.mul_zero]
  · have absent:¬index+1∣degree:=fun divides=>by
      have small:=Nat.le_of_dvd (show 0<degree by omega) divides
      omega
    change _*(if index+1∣degree then _ else 0)=0
    rw [ite_eq_right absent,Rat.mul_zero]

theorem election_UEE_ENTIRE_actual_EXPONENT_covering_PERIOD_bound_IS_complete_EULER_LOG_TRACE
    (content : RationalSeries) (zero : content 0=0) (degree bound : Nat) (within : degree≤bound) :
    electionUEEActualSourceExponentPartialSeries bound content degree=rationalEulerLogTrace content degree := by
  change RatPrefixSum bound (fun index=>mkRat 1 (index+1)*electionUEEAdamsSeries (index+1) content degree)=_
  rw [rat_prefix_sum_truncate _ degree bound within
    (fun index lower upper=>election_UEE_ENTIRE_actual_EXPONENT_complete_PERIOD_LOOP_HAS_ZERO_terms_ABOVE_observed_degree content zero degree index lower)]
  change RatPrefixSum degree (fun index=>mkRat 1 (index+1)*(if index+1∣degree then content (degree/(index+1)) else 0))=
    RatPrefixSum degree (fun index=>if degree%(index+1)=0 then mkRat 1 (index+1)*content (degree/(index+1)) else 0)
  apply rat_prefix_sum_congr
  intro index covered
  by_cases divides:index+1∣degree
  · rw [ite_eq_left divides,ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp divides)]
  · rw [ite_eq_right divides,ite_eq_right (fun modular=>divides (Nat.dvd_iff_mod_eq_zero.mpr modular)),Rat.mul_zero]

theorem election_UEE_ENTIRE_actual_EXPONENT_WHOLE_VECTOR_models_complete_EULER_LOG_TRACE
    (bound : Nat) (values : RationalPolynomial) (content : RationalSeries)
    (input : RationalPolynomialModels bound values content) (zero : content 0=0) :
    RationalPolynomialModels bound (electionUEEActualSourceExponent bound values) (rationalEulerLogTrace content) := by
  have actual:=election_UEE_ENTIRE_actual_EXPONENT_EVERY_partial_PERIOD_LOOP_models_complete_ADAMS_accumulation bound values content input bound
  rw [election_UEE_ENTIRE_actual_EXPONENT_partial_RUN_IS_same_literal_ALL_positive_PERIOD_FOLD] at actual
  exact ⟨actual.1,fun degree within=>(actual.2 degree within).trans
    (election_UEE_ENTIRE_actual_EXPONENT_covering_PERIOD_bound_IS_complete_EULER_LOG_TRACE content zero degree bound within)⟩

theorem election_UEE_ENTIRE_arbitrary_current_A_has_DERIVED_ZERO_CONSTANT_BRANCH
    (rooted : RationalSeries) : electionUEERootedBranchOperator rooted 0=0 := by
  change (0 : Rat)*electionUEERootedWordFactor rooted 0+0=0
  rw [Rat.zero_mul,Rat.zero_add]

theorem election_UEE_ENTIRE_actual_EXPONENT_has_DERIVED_ZERO_CONSTANT_at_EVERY_current_A
    (bound : Nat) (rooted : RationalPolynomial) (series : RationalSeries)
    (input : RationalPolynomialModels bound rooted series) :
    rationalPolynomialRead (electionUEEActualSourceExponent bound (electionUEEActualSourceSeq bound rooted)) 0=0 := by
  have sequence:=election_UEE_ENTIRE_actual_SHIFT_MUL_INV_SEQUENCE_caller_models_complete_BRANCH_operator_of_EVERY_current_A bound rooted series input
  have exponent:=election_UEE_ENTIRE_actual_EXPONENT_WHOLE_VECTOR_models_complete_EULER_LOG_TRACE bound
    (electionUEEActualSourceSeq bound rooted) (electionUEERootedBranchOperator series) sequence
    (election_UEE_ENTIRE_arbitrary_current_A_has_DERIVED_ZERO_CONSTANT_BRANCH series)
  exact exponent.2 0 (Nat.zero_le _)

/-- The entire literal one-round caller, using actual shift/seq,
Adams/division/additive exponent and actual _ser_exp vectors. -/
def electionUEEActualSourceRootedStep (bound : Nat) (rooted : RationalPolynomial) : RationalPolynomial:=
  electionUEEActualSourceSerExp (electionUEEActualSourceExponent bound (electionUEEActualSourceSeq bound rooted))

/-- EVERY current rational A vector, before stabilization, executes
exactly one complete mathematical MSET/SEQUENCE update. -/
theorem election_UEE_ENTIRE_actual_ONE_WHOLE_SOURCE_update_models_complete_ROOTED_operator_for_EVERY_current_A
    (bound : Nat) (rooted : RationalPolynomial) (series : RationalSeries)
    (input : RationalPolynomialModels bound rooted series) :
    RationalPolynomialModels bound (electionUEEActualSourceRootedStep bound rooted) (electionUEERootedMsetSequenceOperator series) := by
  have sequence:=election_UEE_ENTIRE_actual_SHIFT_MUL_INV_SEQUENCE_caller_models_complete_BRANCH_operator_of_EVERY_current_A bound rooted series input
  have exponent:=election_UEE_ENTIRE_actual_EXPONENT_WHOLE_VECTOR_models_complete_EULER_LOG_TRACE bound
    (electionUEEActualSourceSeq bound rooted) (electionUEERootedBranchOperator series) sequence
    (election_UEE_ENTIRE_arbitrary_current_A_has_DERIVED_ZERO_CONSTANT_BRANCH series)
  exact election_UEE_ENTIRE_actual_SER_EXP_WHOLE_VECTOR_models_complete_formal_EXP bound _ _ exponent

/-- Source initialization is the literal fresh zero vector and A[0]=1. -/
def electionUEEActualSourceRootedRun (bound : Nat) : Nat→RationalPolynomial
  | 0=>(rationalPolynomialZero bound).set 0 1
  | rounds+1=>electionUEEActualSourceRootedStep bound (electionUEEActualSourceRootedRun bound rounds)

def electionUEEActualSourceRooted (bound : Nat) : RationalPolynomial:=
  (List.range (bound+1)).foldl (fun stored _=>electionUEEActualSourceRootedStep bound stored)
    ((rationalPolynomialZero bound).set 0 1)

theorem election_UEE_ENTIRE_actual_ROOTED_partial_RUN_IS_same_literal_initialization_and_WHOLE_UPDATE_FOLD
    (bound rounds : Nat) : electionUEEActualSourceRootedRun bound rounds=
      (List.range rounds).foldl (fun stored _=>electionUEEActualSourceRootedStep bound stored)
        ((rationalPolynomialZero bound).set 0 1) := by
  induction rounds with
  | zero=>rfl
  | succ rounds ih=>
    rw [List.range_succ,List.foldl_append]
    exact congrArg (electionUEEActualSourceRootedStep bound) ih

/-- EVERY actual complete source round has the genuine full formal
iterate model, starting from its literal A[0]=1 vector. -/
theorem election_UEE_ENTIRE_actual_EVERY_ROOTED_SOURCE_iteration_models_COMPLETE_formal_iterate
    (bound rounds : Nat) :
    RationalPolynomialModels bound (electionUEEActualSourceRootedRun bound rounds)
      (electionUEERootedSeriesIterate rationalSeriesOne rounds) := by
  induction rounds with
  | zero=>
    have initialized:(rationalPolynomialZero bound).set 0 1=rationalPolynomialOne bound:=by
      simp only [rationalPolynomialZero,rationalPolynomialOne,List.replicate_succ,List.set_cons_zero]
    change RationalPolynomialModels bound ((rationalPolynomialZero bound).set 0 1) rationalSeriesOne
    rw [initialized]
    exact rational_polynomial_one_models bound
  | succ rounds ih=>exact election_UEE_ENTIRE_actual_ONE_WHOLE_SOURCE_update_models_complete_ROOTED_operator_for_EVERY_current_A bound _ _ ih

/-- The missing upstream bridge: ALL N+1 actual source vector updates
from actual initialization produce the ENTIRE genuine original A vector,
at EVERY N. No coefficient truncation is substituted for the source loop. -/
theorem election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR
    (bound : Nat) : RationalPolynomialModels bound (electionUEEActualSourceRooted bound) electionUEEOriginalRootedRationalSeries := by
  have actual:=election_UEE_ENTIRE_actual_EVERY_ROOTED_SOURCE_iteration_models_COMPLETE_formal_iterate bound (bound+1)
  rw [election_UEE_ENTIRE_actual_ROOTED_partial_RUN_IS_same_literal_initialization_and_WHOLE_UPDATE_FOLD] at actual
  have convergence:=election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_updates_recover_ALL_original_coefficients_through_EVERY_N bound rationalSeriesOne
  exact ⟨actual.1,fun degree within=>(actual.2 degree within).trans (convergence degree within)⟩

theorem election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_returns_EXACT_ENTIRE_original_A_coefficient_VECTOR
    (bound : Nat) : electionUEEActualSourceRooted bound=rationalPolynomialOfSeries bound electionUEEOriginalRootedRationalSeries :=
  election_UEE_ENTIRE_exact_VECTOR_MODEL_IS_ENTIRE_original_coefficient_VECTOR bound _ _
    (election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR bound)

/-- The entire actual rational calculation, without a supplied genuine
A hypothesis: source initialization, N+1 updates and final U calculation. -/
def electionUEEActualSourceWholeRational (bound : Nat) : RationalPolynomial:=
  electionUEEActualSourceUnrootedFromA bound (electionUEEActualSourceRooted bound)

theorem election_UEE_ENTIRE_actual_WHOLE_SOURCE_initialization_N_PLUS_ONE_and_final_CYC_INCIDENCE_models_ENTIRE_original_U_GRAPH_CLASS_counts
    (bound : Nat) : RationalPolynomialModels bound (electionUEEActualSourceWholeRational bound) electionUEEOriginalNonemptyUnrootedRationalSeries :=
  election_UEE_ENTIRE_actual_final_CYC_minus_INCIDENCE_WHOLE_VECTOR_models_ENTIRE_original_UNROOTED_GRAPH_CLASS_counts bound _
    (election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR bound)

theorem election_UEE_ENTIRE_actual_WHOLE_SOURCE_final_DENOMINATOR_assertion_IS_DERIVED_from_original_GRAPH_counts
    (bound : Nat) : ∀ value∈electionUEEActualSourceWholeRational bound,value.den=1 :=
  election_UEE_ENTIRE_actual_final_UNROOTED_on_genuine_A_passes_EVERY_original_DENOMINATOR_assertion bound _
    (election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR bound)

def electionUEEActualSourceWholeTerms (bound : Nat) : List Int:=
  (electionUEEActualSourceWholeRational bound).map electionUEEActualSourceFractionInt

/-- Entire cold mathematical source body, ALL orders and all requested
cells, now returns the actual original unlabeled UEE graph-class counts.
Negative inputs, public cache/runtime and complete source binding remain
separate mandatory PROGRAM clauses. -/
theorem election_UEE_ENTIRE_actual_WHOLE_SOURCE_initialization_N_PLUS_ONE_CYC_INCIDENCE_DENOMINATOR_INT_returns_ENTIRE_original_U_count_VECTOR
    (bound : Nat) : electionUEEActualSourceWholeTerms bound=
      (List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int)) :=
  election_UEE_ENTIRE_actual_final_CYC_INCIDENCE_DENOMINATOR_INT_caller_returns_ENTIRE_original_UNROOTED_count_VECTOR bound _
    (election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR bound)

def electionUEEActualSourceDenominatorCheck (values : RationalPolynomial) : Bool:=
  values.all (fun value=>value.den==1)

/-- None records the actual assertion failure, rather than assuming
that integrality holds before executing the final source guard. -/
def electionUEEActualSourceWholeAssertedBody (bound : Nat) : Option (List Int):=
  if electionUEEActualSourceDenominatorCheck (electionUEEActualSourceWholeRational bound) then
    some (electionUEEActualSourceWholeTerms bound) else none

theorem election_UEE_ENTIRE_actual_WHOLE_SOURCE_DENOMINATOR_BOOL_guard_is_TRUE_at_EVERY_order
    (bound : Nat) : electionUEEActualSourceDenominatorCheck (electionUEEActualSourceWholeRational bound)=true := by
  apply List.all_eq_true.mpr
  intro value member
  exact beq_iff_eq.mpr (election_UEE_ENTIRE_actual_WHOLE_SOURCE_final_DENOMINATOR_assertion_IS_DERIVED_from_original_GRAPH_counts bound value member)

/-- The entire actual asserted cold calculation succeeds, including
its denominator test and signed integer conversion, with no genuine-A
or stabilization premise. All requested orders are original graph counts. -/
theorem election_UEE_ENTIRE_actual_WHOLE_SOURCE_ASSERTED_BODY_succeeds_and_returns_ENTIRE_original_U_count_VECTOR
    (bound : Nat) : electionUEEActualSourceWholeAssertedBody bound=
      some ((List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int))) := by
  unfold electionUEEActualSourceWholeAssertedBody
  rw [election_UEE_ENTIRE_actual_WHOLE_SOURCE_DENOMINATOR_BOOL_guard_is_TRUE_at_EVERY_order]
  exact congrArg some (election_UEE_ENTIRE_actual_WHOLE_SOURCE_initialization_N_PLUS_ONE_CYC_INCIDENCE_DENOMINATOR_INT_returns_ENTIRE_original_U_count_VECTOR bound)

theorem election_UEE_ENTIRE_actual_WHOLE_COLD_SOURCE_ZERO_request_succeeds_with_literal_ZERO_term :
    electionUEEActualSourceWholeAssertedBody 0=some [0] := by
  rw [election_UEE_ENTIRE_actual_WHOLE_SOURCE_ASSERTED_BODY_succeeds_and_returns_ENTIRE_original_U_count_VECTOR]
  change some [(electionUEEOriginalNonemptyUnrootedClassNumber 0 : Int)]=some [0]
  rw [election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO]
  rfl

/-- The complete original A/B/S/U vector package from the actual cold
source, including the literal successful assertion. No desired grammar,
extra state premise, supplied model or finite sample enters this result. -/
theorem election_UEE_ENTIRE_actual_WHOLE_COLD_SOURCE_recovers_ALL_original_A_B_S_U_vectors_and_ASSERTED_integer_counts
    (bound : Nat) :
    RationalPolynomialModels bound (electionUEEActualSourceRooted bound) electionUEEOriginalRootedRationalSeries ∧
    RationalPolynomialModels bound (electionUEEActualSourceShift bound (electionUEEActualSourceRooted bound)) electionUEEOriginalChildRationalSeries ∧
    RationalPolynomialModels bound (electionUEEActualSourceSeq bound (electionUEEActualSourceRooted bound)) electionUEEOriginalBranchRationalSeries ∧
    RationalPolynomialModels bound (electionUEEActualSourceWholeRational bound) electionUEEOriginalNonemptyUnrootedRationalSeries ∧
    electionUEEActualSourceDenominatorCheck (electionUEEActualSourceWholeRational bound)=true ∧
    electionUEEActualSourceWholeAssertedBody bound=
      some ((List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int))) := by
  have rooted:=election_UEE_ENTIRE_actual_N_PLUS_ONE_ROOTED_SOURCE_iterations_model_ENTIRE_original_A_GRAPH_CLASS_count_VECTOR bound
  have child:=election_UEE_ENTIRE_actual_SHIFT_VECTOR_from_EVERY_current_A_models_exact_x_TIMES_A bound _ _ rooted
  rw [←election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA] at child
  exact ⟨rooted,child,election_UEE_ENTIRE_actual_SEQUENCE_caller_on_genuine_original_A_models_ENTIRE_original_BRANCH_counts bound _ rooted,
    election_UEE_ENTIRE_actual_WHOLE_SOURCE_initialization_N_PLUS_ONE_and_final_CYC_INCIDENCE_models_ENTIRE_original_U_GRAPH_CLASS_counts bound,
    election_UEE_ENTIRE_actual_WHOLE_SOURCE_DENOMINATOR_BOOL_guard_is_TRUE_at_EVERY_order bound,
    election_UEE_ENTIRE_actual_WHOLE_SOURCE_ASSERTED_BODY_succeeds_and_returns_ENTIRE_original_U_count_VECTOR bound⟩

end


section
open Classical

/-- The independent _unlabeled_uee_state terms dictionary. The same
verified generic dictionary/reply representation is used at a distinct
outer state level, so it does not alias the all-valid terms dictionary. -/
abbrev ElectionUEEPublicState (Other : Type):=ElectionAVPublicScalarState Other
abbrev ElectionUEEPublicReply (Other : Type):=ElectionAVPublicScalarReply Other
abbrev ElectionUEEPublicCountReply (Other : Type):=ElectionAVPublicScalarCountReply Other

noncomputable def electionUEEPublicOriginalTerms (bound : Nat) : List Int:=
  (List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int))

theorem election_UEE_ENTIRE_public_original_terms_exact_LENGTH (bound : Nat) :
    (electionUEEPublicOriginalTerms bound).length=bound+1 := by
  simp only [electionUEEPublicOriginalTerms,List.length_map,List.length_range]

theorem election_UEE_ENTIRE_public_original_terms_EVERY_containing_PREFIX (first last : Nat) (within : first≤last) :
    (electionUEEPublicOriginalTerms last).take (first+1)=electionUEEPublicOriginalTerms first := by
  apply List.ext_getElem
  · simp only [List.length_take,election_UEE_ENTIRE_public_original_terms_exact_LENGTH]
    omega
  · intro degree left right
    simp only [List.getElem_take,electionUEEPublicOriginalTerms,List.getElem_map,List.getElem_range]

theorem election_UEE_ENTIRE_public_original_terms_EVERY_native_INDEX
    (bound index : Nat) (within : index≤bound) :
    (electionUEEPublicOriginalTerms bound)[index]?=some (electionUEEOriginalNonemptyUnrootedClassNumber index : Int) := by
  rw [List.getElem?_eq_getElem (by rw [election_UEE_ENTIRE_public_original_terms_exact_LENGTH];omega)]
  simp only [electionUEEPublicOriginalTerms,List.getElem_map,List.getElem_range]

def electionUEEPublicAssertConvert (plain : RationalPolynomial) : Except ElectionAVPublicScalarError (List Int):=
  if electionUEEActualSourceDenominatorCheck plain then .ok (plain.map electionUEEActualSourceFractionInt)
  else .error (.assertion plain)

def electionUEEPublicCold {Other : Type} (other : Other) : ElectionUEEPublicState Other:=⟨none,other⟩

/-- Actual miss: execute the whole literal vector body, then assert,
convert, write only terms, and return the SAME computed list. -/
def electionUEEPublicMiss {Other : Type} (bound : Nat) (state : ElectionUEEPublicState Other) : ElectionUEEPublicReply Other:=
  match electionUEEPublicAssertConvert (electionUEEActualSourceWholeRational bound) with
  | .error error=>⟨state,.error error⟩
  | .ok terms=>⟨{state with terms:=some terms},.ok terms⟩

/-- The negative guard precedes the dictionary read. The literal strict
length test and slice are retained for arbitrary, even invalid, contents. -/
def electionUEEPublicQuery {Other : Type} (request : Int) (state : ElectionUEEPublicState Other) : ElectionUEEPublicReply Other:=
  if request<0 then ⟨state,.ok []⟩ else
    match state.terms with
    | none=>electionUEEPublicMiss request.toNat state
    | some old=>if request.toNat<old.length then ⟨state,.ok (old.take (request.toNat+1))⟩
      else electionUEEPublicMiss request.toNat state

def ElectionUEEPublicCacheModels {Other : Type} (state : ElectionUEEPublicState Other) : Prop:=
  ∀ terms,state.terms=some terms→∃ bound,terms=electionUEEPublicOriginalTerms bound

theorem election_UEE_ENTIRE_public_COLD_empty_terms_dictionary_has_NO_assumed_count_contents
    {Other : Type} (other : Other) : ElectionUEEPublicCacheModels (electionUEEPublicCold other) := by
  intro terms impossible
  cases impossible

theorem election_UEE_ENTIRE_public_actual_ASSERT_CONVERSION_of_complete_source_BODY_returns_ENTIRE_original_count_VECTOR
    (bound : Nat) : electionUEEPublicAssertConvert (electionUEEActualSourceWholeRational bound)=.ok (electionUEEPublicOriginalTerms bound) := by
  unfold electionUEEPublicAssertConvert
  rw [election_UEE_ENTIRE_actual_WHOLE_SOURCE_DENOMINATOR_BOOL_guard_is_TRUE_at_EVERY_order]
  exact congrArg Except.ok
    (election_UEE_ENTIRE_actual_WHOLE_SOURCE_initialization_N_PLUS_ONE_CYC_INCIDENCE_DENOMINATOR_INT_returns_ENTIRE_original_U_count_VECTOR bound)

/-- Actual computation supplies the miss result and write; no stored
count table, successful-call or original-A premise is assumed. -/
theorem election_UEE_ENTIRE_public_actual_EVERY_MISS_executes_whole_source_ASSERT_INT_then_stores_and_returns_SAME_original_terms
    {Other : Type} (bound : Nat) (state : ElectionUEEPublicState Other) :
    electionUEEPublicMiss bound state=
      ⟨{state with terms:=some (electionUEEPublicOriginalTerms bound)},.ok (electionUEEPublicOriginalTerms bound)⟩ := by
  rw [electionUEEPublicMiss,election_UEE_ENTIRE_public_actual_ASSERT_CONVERSION_of_complete_source_BODY_returns_ENTIRE_original_count_VECTOR]

theorem election_UEE_ENTIRE_public_actual_NEGATIVE_guard_returns_EMPTY_before_cache_read_or_body
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionUEEPublicState Other) :
    electionUEEPublicQuery request state=⟨state,.ok []⟩ := by
  rw [electionUEEPublicQuery,ite_eq_left negative]

theorem election_UEE_ENTIRE_public_actual_STRICT_WARM_HIT_returns_literal_SLICE_and_identical_ALL_state
    {Other : Type} (request : Int) (nonnegative : 0≤request) (state : ElectionUEEPublicState Other)
    (old : List Int) (stored : state.terms=some old) (fits : request.toNat<old.length) :
    electionUEEPublicQuery request state=⟨state,.ok (old.take (request.toNat+1))⟩ := by
  rw [electionUEEPublicQuery,ite_eq_right (by omega),stored]
  dsimp only
  rw [ite_eq_left fits]

theorem election_UEE_ENTIRE_public_actual_EQUAL_LENGTH_or_SHORT_cache_RECOMPUTES_whole_body
    {Other : Type} (request : Int) (nonnegative : 0≤request) (state : ElectionUEEPublicState Other)
    (old : List Int) (stored : state.terms=some old) (short : old.length≤request.toNat) :
    electionUEEPublicQuery request state=electionUEEPublicMiss request.toNat state := by
  rw [electionUEEPublicQuery,ite_eq_right (by omega),stored]
  dsimp only
  rw [ite_eq_right (by omega)]

/-- Every nonnegative request, including ZERO, has its original count
vector through a genuinely derived cache. All other state is identical. -/
theorem election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals
    {Other : Type} (bound : Nat) (state : ElectionUEEPublicState Other) (safe : ElectionUEEPublicCacheModels state) :
    (electionUEEPublicQuery (bound:Int) state).value=.ok (electionUEEPublicOriginalTerms bound) ∧
    ElectionUEEPublicCacheModels (electionUEEPublicQuery (bound:Int) state).cache ∧
    (electionUEEPublicQuery (bound:Int) state).cache.other=state.other := by
  have miss:=election_UEE_ENTIRE_public_actual_EVERY_MISS_executes_whole_source_ASSERT_INT_then_stores_and_returns_SAME_original_terms bound state
  have missSafe:ElectionUEEPublicCacheModels {state with terms:=some (electionUEEPublicOriginalTerms bound)}:=by
    intro terms found
    exact ⟨bound,(Option.some.inj found).symm⟩
  rw [electionUEEPublicQuery,ite_eq_right (by omega : ¬(bound:Int)<0),Int.toNat_natCast]
  cases found:state.terms with
  | none=>rw [miss];exact ⟨rfl,missSafe,rfl⟩
  | some old=>
    dsimp only
    by_cases fits:bound<old.length
    · rw [ite_eq_left fits]
      obtain ⟨storedBound,original⟩:=safe old found
      have within:bound≤storedBound:=by rw [original,election_UEE_ENTIRE_public_original_terms_exact_LENGTH] at fits;omega
      have sliced:old.take (bound+1)=electionUEEPublicOriginalTerms bound:=
        (congrArg (fun row : List Int=>row.take (bound+1)) original).trans
          (election_UEE_ENTIRE_public_original_terms_EVERY_containing_PREFIX bound storedBound within)
      exact ⟨congrArg Except.ok sliced,safe,rfl⟩
    · rw [ite_eq_right fits,miss];exact ⟨rfl,missSafe,rfl⟩

theorem election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals
    {Other : Type} (request : Int) (state : ElectionUEEPublicState Other) (safe : ElectionUEEPublicCacheModels state) :
    (electionUEEPublicQuery request state).value=
      .ok (if request<0 then [] else electionUEEPublicOriginalTerms request.toNat) ∧
    ElectionUEEPublicCacheModels (electionUEEPublicQuery request state).cache ∧
    (electionUEEPublicQuery request state).cache.other=state.other := by
  by_cases negative:request<0
  · rw [election_UEE_ENTIRE_public_actual_NEGATIVE_guard_returns_EMPTY_before_cache_read_or_body request negative state,ite_eq_left negative]
    exact ⟨rfl,safe,rfl⟩
  · rw [ite_eq_right negative]
    have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
    rw [←natural]
    simpa only [Int.toNat_natCast] using
      election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals request.toNat state safe

/-- Count wrapper indexes AFTER the SAME actual sequence query, keeping
its cache even if Python list indexing fails. -/
def electionUEEPublicCountQuery {Other : Type} (request : Int) (state : ElectionUEEPublicState Other) : ElectionUEEPublicCountReply Other:=
  let reply:=electionUEEPublicQuery request state
  ⟨reply.cache,reply.value.bind (fun terms=>electionAVPublicScalarPythonIndex terms request)⟩

theorem election_UEE_ENTIRE_public_actual_COUNT_wrapper_retains_SAME_sequence_cache_before_indexing
    {Other : Type} (request : Int) (state : ElectionUEEPublicState Other) :
    (electionUEEPublicCountQuery request state).cache=(electionUEEPublicQuery request state).cache := rfl

theorem election_UEE_ENTIRE_public_actual_COUNT_wrapper_EVERY_nonnegative_index_returns_original_GRAPH_CLASS_count
    {Other : Type} (bound : Nat) (state : ElectionUEEPublicState Other) (safe : ElectionUEEPublicCacheModels state) :
    (electionUEEPublicCountQuery (bound:Int) state).value=.ok (electionUEEOriginalNonemptyUnrootedClassNumber bound : Int) := by
  have query:=(election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals bound state safe).1
  change Except.bind _ _=_
  rw [query]
  change electionAVPublicScalarPythonIndex (electionUEEPublicOriginalTerms bound) (bound:Int)=_
  rw [electionAVPublicScalarPythonIndex,ite_eq_right (by omega : ¬(bound:Int)<0),ite_eq_right (by omega : ¬(bound:Int)<0),Int.toNat_natCast,
    election_UEE_ENTIRE_public_original_terms_EVERY_native_INDEX bound bound (Nat.le_refl _)]

theorem election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionUEEPublicState Other) :
    electionUEEPublicCountQuery request state=⟨state,.error (.indexError "list index out of range")⟩ := by
  unfold electionUEEPublicCountQuery
  rw [election_UEE_ENTIRE_public_actual_NEGATIVE_guard_returns_EMPTY_before_cache_read_or_body request negative state]
  change ({cache:=state,value:=electionAVPublicScalarPythonIndex [] request} : ElectionUEEPublicCountReply Other)=_
  rw [electionAVPublicScalarPythonIndex,ite_eq_left negative]
  simp only [List.length_nil,Int.natCast_zero,Int.zero_add]
  rw [ite_eq_left negative]

/-- One actual shared runtime: UEE terms, the DISTINCT all-valid terms,
and every existing PARTS/native cache remain independent source fields. -/
abbrev ElectionUEEPublicJoinedState (Other : Type):=
  ElectionUEEPublicState (ElectionAVPublicScalarJoinedState Other)

inductive ElectionUEEPublicJoinedRequest where
  | lower (request : ElectionAVPublicScalarJoinedRequest)
  | sequence (request : Int)
  | count (request : Int)

noncomputable def electionUEEPublicJoinedStep {Other : Type} (state : ElectionUEEPublicJoinedState Other) :
    ElectionUEEPublicJoinedRequest→ElectionUEEPublicJoinedState Other
  | .lower request=>{state with other:=electionAVPublicScalarJoinedStep state.other request}
  | .sequence request=>(electionUEEPublicQuery request state).cache
  | .count request=>(electionUEEPublicCountQuery request state).cache

def ElectionUEEPublicJoinedModels {Other : Type} (state : ElectionUEEPublicJoinedState Other) : Prop:=
  ElectionUEEPublicCacheModels state ∧ ElectionAVPublicScalarJoinedModels state.other

noncomputable def electionUEEPublicJoinedCold {Other : Type} : ElectionUEEPublicJoinedState Other:=
  electionUEEPublicCold electionAVPublicScalarJoinedCold

theorem election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedModels state) (request : ElectionUEEPublicJoinedRequest) :
    ElectionUEEPublicJoinedModels (electionUEEPublicJoinedStep state request) := by
  cases request with
  | lower request=>
    exact ⟨models.1,election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches env state.other models.2 request⟩
  | sequence request=>
    have next:=election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionAVPublicScalarJoinedModels (electionUEEPublicQuery request state).cache.other
    rw [next.2.2];exact models.2
  | count request=>
    have next:=election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionAVPublicScalarJoinedModels (electionUEEPublicQuery request state).cache.other
    rw [next.2.2];exact models.2

theorem election_UEE_ENTIRE_actual_UEE_calls_frame_ALL_lower_globals_and_lower_calls_frame_WHOLE_UEE_dictionary
    {Other : Type} (state : ElectionUEEPublicJoinedState Other) (request : Int)
    (safe : ElectionUEEPublicCacheModels state) (lower : ElectionAVPublicScalarJoinedRequest) :
    (electionUEEPublicJoinedStep state (.sequence request)).other=state.other ∧
    (electionUEEPublicJoinedStep state (.count request)).other=state.other ∧
    (electionUEEPublicJoinedStep state (.lower lower)).terms=state.terms := by
  have query:=(election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state safe).2.2
  exact ⟨query,query,rfl⟩

noncomputable def electionUEEPublicJoinedHistory {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) : ElectionUEEPublicJoinedState Other:=
  requests.foldl electionUEEPublicJoinedStep electionUEEPublicJoinedCold

/-- EVERY finite interleaving from literal cold dictionaries DERIVES
all original cache semantics. No successful-query, trusted count table,
prefix experiment or arbitrary stored-content hypothesis is assumed. -/
theorem election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) :
    ElectionUEEPublicJoinedModels (electionUEEPublicJoinedHistory (Other:=Other) requests) := by
  have loop:∀ (requests : List ElectionUEEPublicJoinedRequest) (state : ElectionUEEPublicJoinedState Other),
      ElectionUEEPublicJoinedModels state→ElectionUEEPublicJoinedModels (requests.foldl electionUEEPublicJoinedStep state):=by
    intro requests
    induction requests with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models env state models request)
  exact loop requests electionUEEPublicJoinedCold
    ⟨election_UEE_ENTIRE_public_COLD_empty_terms_dictionary_has_NO_assumed_count_contents _,
      election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models env []⟩

/-- END-TO-END original UEE counts after EVERY actual mixed history:
the literal source initialization/N+1/CYC/assert/int body, cache schedule,
strict slicing and scalar wrapper all join the SAME original graph stock. -/
theorem election_UEE_ENTIRE_after_EVERY_actual_COLD_MIXED_HISTORY_public_SEQUENCE_COUNT_return_ENTIRE_original_GRAPH_CLASS_counts
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) (bound : Nat) :
    let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
    (electionUEEPublicQuery (bound:Int) state).value=.ok (electionUEEPublicOriginalTerms bound) ∧
    (electionUEEPublicCountQuery (bound:Int) state).value=.ok (electionUEEOriginalNonemptyUnrootedClassNumber bound : Int) ∧
    ElectionUEEPublicJoinedModels (electionUEEPublicQuery (bound:Int) state).cache ∧
    (electionUEEPublicQuery (bound:Int) state).cache.other=state.other := by
  dsimp only
  let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
  have models:=election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models env (Other:=Other) requests
  have sequence:=election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals bound state models.1
  have count:=election_UEE_ENTIRE_public_actual_COUNT_wrapper_EVERY_nonnegative_index_returns_original_GRAPH_CLASS_count bound state models.1
  refine ⟨sequence.1,count,⟨sequence.2.1,?_⟩,sequence.2.2⟩
  rw [sequence.2.2];exact models.2

/-- Erasing UEE requests gives the EXACT previously verified lower
history, including every lower return-cache effect. UEE calls have not
been replaced by an isolated cache model in the shared runtime. -/
theorem election_UEE_ENTIRE_EVERY_actual_MIXED_HISTORY_has_EXACT_existing_lower_HISTORY_projection
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) :
    (electionUEEPublicJoinedHistory (Other:=Other) requests).other=
      electionAVPublicScalarJoinedHistory (Other:=Other)
        (requests.filterMap (fun request=>match request with | .lower lower=>some lower | _=>none)) := by
  have loop:∀ (requests : List ElectionUEEPublicJoinedRequest) (state : ElectionUEEPublicJoinedState Other),
      ElectionUEEPublicJoinedModels state→
      (requests.foldl electionUEEPublicJoinedStep state).other=
        (requests.filterMap (fun request=>match request with | .lower lower=>some lower | _=>none)).foldl
          electionAVPublicScalarJoinedStep state.other:=by
    intro requests
    induction requests with
    | nil=>intro state models;rfl
    | cons request rest ih=>
      intro state models
      have next:=election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models env state models request
      change (rest.foldl electionUEEPublicJoinedStep (electionUEEPublicJoinedStep state request)).other=_
      rw [ih _ next]
      cases request with
      | lower lower=>rfl
      | sequence request=>
        have frame:=(election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1).2.2
        change (rest.filterMap (fun item=>match item with | .lower lower=>some lower | _=>none)).foldl
          electionAVPublicScalarJoinedStep (electionUEEPublicQuery request state).cache.other=_
        rw [frame]
        rfl
      | count request=>
        have frame:=(election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1).2.2
        change (rest.filterMap (fun item=>match item with | .lower lower=>some lower | _=>none)).foldl
          electionAVPublicScalarJoinedStep (electionUEEPublicQuery request state).cache.other=_
        rw [frame]
        rfl
  exact loop requests electionUEEPublicJoinedCold
    (election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models env (Other:=Other) [])

/-- EVERY integer request after EVERY cold shared history, including
negative list return versus scalar IndexError, literal strict cache
behavior and the original zero coefficient, with all lower state framed. -/
theorem election_UEE_ENTIRE_after_EVERY_actual_COLD_SHARED_HISTORY_ALL_INTEGER_SEQUENCE_COUNT_original_counts_errors_and_same_lower_state
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) (request : Int) :
    let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
    (electionUEEPublicQuery request state).value=.ok (if request<0 then [] else electionUEEPublicOriginalTerms request.toNat) ∧
    (electionUEEPublicCountQuery request state).value=
      (if request<0 then .error (.indexError "list index out of range")
       else .ok (electionUEEOriginalNonemptyUnrootedClassNumber request.toNat : Int)) ∧
    ElectionUEEPublicJoinedModels (electionUEEPublicQuery request state).cache ∧
    (electionUEEPublicQuery request state).cache.other=state.other := by
  dsimp only
  let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
  have models:=election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models env (Other:=Other) requests
  have sequence:=election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1
  refine ⟨sequence.1,?_,⟨sequence.2.1,?_⟩,sequence.2.2⟩
  · by_cases negative:request<0
    · rw [ite_eq_left negative,election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change request negative state]
    · rw [ite_eq_right negative]
      have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
      rw [←natural]
      simpa only [Int.toNat_natCast] using election_UEE_ENTIRE_public_actual_COUNT_wrapper_EVERY_nonnegative_index_returns_original_GRAPH_CLASS_count request.toNat state models.1
  · rw [sequence.2.2];exact models.2

/-- UEE zero has a successful fresh computation and exactly the same
zero count after any warm history, unlike the distinct all-valid API. -/
theorem election_UEE_ENTIRE_after_EVERY_actual_COLD_SHARED_HISTORY_ZERO_SEQUENCE_and_COUNT_return_literal_ZERO
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) :
    let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
    (electionUEEPublicQuery 0 state).value=.ok [0] ∧ (electionUEEPublicCountQuery 0 state).value=.ok 0 := by
  have actual:=election_UEE_ENTIRE_after_EVERY_actual_COLD_MIXED_HISTORY_public_SEQUENCE_COUNT_return_ENTIRE_original_GRAPH_CLASS_counts env (Other:=Other) requests 0
  have terms:electionUEEPublicOriginalTerms 0=[0]:=by
    change [(electionUEEOriginalNonemptyUnrootedClassNumber 0 : Int)]=[0]
    rw [election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO]
    rfl
  refine ⟨actual.1.trans (congrArg Except.ok terms),?_⟩
  rw [election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO] at actual
  exact actual.2.1

end


section
open Classical

/-- Any actual zero-constant integer EGF content has the same complete
cycle-log normalization; no special original B coefficient is assumed. -/
theorem election_UEE_ENTIRE_ZERO_CONSTANT_INTEGER_content_CYCLE_composition_normalizes_to_complete_inverse_LOG_POWER
    (inner : IntegerSeries) (zero : inner 0=0) :
    normalizeExponentialSeries (exponentialSeriesCompose electionUEECycleLogIntegerSeries inner)=
      electionUEEInverseLogPowerSeries (normalizeExponentialSeries inner) := by
  rw [normalized_series_composition _ _ zero]
  funext degree
  change RatPrefixSum (degree+1) (fun index=>normalizeExponentialSeries electionUEECycleLogIntegerSeries index*
    rationalSeriesPower (normalizeExponentialSeries inner) index degree)=_
  rw [election_UEE_ENTIRE_RATIONAL_prefix_sum_IS_first_term_plus_ALL_positive_terms]
  change (0 : Rat)*rationalSeriesPower (normalizeExponentialSeries inner) 0 degree+_=_
  rw [Rat.zero_mul,Rat.zero_add]
  apply rat_prefix_sum_congr
  intro index bound
  rw [election_UEE_ENTIRE_factorial_CYCLE_integer_LOG_normalizes_TO_actual_reciprocal_coefficients,
    ite_eq_right (Nat.succ_ne_zero _)]

/-- The complete established formal logarithm meaning, for every
normalized zero-constant integer content, is derived from the genuine
factorial-cycle exponential and exact unit-product characterization. -/
theorem election_UEE_ENTIRE_ZERO_CONSTANT_INTEGER_content_inverse_LOG_POWER_IS_genuine_LOG_ONE_OVER_ONE_MINUS_content
    (inner : IntegerSeries) (zero : inner 0=0) :
    electionUEEInverseLogPowerSeries (normalizeExponentialSeries inner)=
      rationalSeriesLog (rationalUnitQuotient
        (fun degree=>rationalSeriesOne degree-normalizeExponentialSeries inner degree) rationalSeriesOne) := by
  have inverse:=congrArg (fun content : IntegerSeries=>exponentialSeriesCompose content inner)
    election_UEE_ENTIRE_actual_FACTORIAL_PERMUTATION_series_times_ONE_MINUS_VARIABLE_IS_ONE
  rw [exponential_compose_product,exponential_compose_subtract] at inverse
  simp only [exponential_compose_one,exponential_compose_variable inner zero] at inverse
  have actualInverse:=congrArg normalizeExponentialSeries inverse
  simp only [normalized_series_product,normalized_series_subtract,normalized_series_one] at actualInverse
  have exponential:=congrArg normalizeExponentialSeries (exponential_exp_compose electionUEECycleLogIntegerSeries inner)
  rw [election_UEE_ENTIRE_actual_FACTORIAL_CYCLE_integer_LOG_EXP_IS_PERMUTATION_series,normalized_series_exp,
    election_UEE_ENTIRE_ZERO_CONSTANT_INTEGER_content_CYCLE_composition_normalizes_to_complete_inverse_LOG_POWER inner zero] at exponential
  rw [exponential] at actualInverse
  have constant:normalizeExponentialSeries inner 0=0:=by
    change mkRat (inner 0) (Factorial 0)=0
    rw [zero,Rat.zero_mkRat]
  have unit:(fun degree=>rationalSeriesOne degree-normalizeExponentialSeries inner degree) 0=1:=by
    change (1 : Rat)-normalizeExponentialSeries inner 0=1
    rw [constant,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]
  have genuineExp:=rational_unit_quotient_unique
    (fun degree=>rationalSeriesOne degree-normalizeExponentialSeries inner degree) rationalSeriesOne
    (rationalSeriesExp (electionUEEInverseLogPowerSeries (normalizeExponentialSeries inner))) unit
    ((election_UEE_ENTIRE_rational_CAUCHY_product_commutes _ _).trans actualInverse)
  have logarithm:=election_UEE_ENTIRE_arbitrary_ZERO_CONSTANT_RATIONAL_series_IS_LOG_of_its_formal_EXP
    (electionUEEInverseLogPowerSeries (normalizeExponentialSeries inner)) rfl
  rw [genuineExp] at logarithm
  exact logarithm

/-- An explicit integral factorial lift of the original substituted
B(x^period). No integrality premise is supplied by the caller. -/
noncomputable def electionUEEOriginalAdamsChildFactorialIntegerSeries (period : Nat) : IntegerSeries:=
  fun degree=>if period∣degree then (Factorial degree : Int)*(electionUEEActualGradedChildNumber (degree/period) : Int) else 0

theorem election_UEE_ENTIRE_original_ADAMS_B_factorial_lift_HAS_DERIVED_ZERO_constant (period : Nat) :
    electionUEEOriginalAdamsChildFactorialIntegerSeries period 0=0 := by
  simp only [electionUEEOriginalAdamsChildFactorialIntegerSeries,Nat.dvd_zero,ite_true,Nat.zero_div,
    election_UEE_ENTIRE_actual_ZERO_weight_CHILD_class_count_IS_ZERO,Int.natCast_zero,Int.mul_zero]

theorem election_UEE_ENTIRE_original_ADAMS_B_factorial_lift_normalizes_to_ENTIRE_substituted_B (period : Nat) :
    normalizeExponentialSeries (electionUEEOriginalAdamsChildFactorialIntegerSeries period)=
      electionUEEAdamsSeries period electionUEEOriginalChildRationalSeries := by
  funext degree
  by_cases divides:period∣degree
  · change mkRat (if period∣degree then (Factorial degree : Int)*(electionUEEActualGradedChildNumber (degree/period) : Int) else 0)
      (Factorial degree)=(if period∣degree then (electionUEEActualGradedChildNumber (degree/period) : Rat) else 0)
    rw [ite_eq_left divides,ite_eq_left divides]
    have cancel:=Rat.mkRat_mul_left (n:=(electionUEEActualGradedChildNumber (degree/period) : Int)) (d:=1) (factorial_nonzero degree)
    simpa only [Nat.mul_one,mk_rat_integer,Rat.intCast_natCast] using cancel
  · change mkRat (if period∣degree then _ else 0) (Factorial degree)=(if period∣degree then _ else 0)
    rw [ite_eq_right divides,ite_eq_right divides,Rat.zero_mkRat]

theorem election_UEE_ENTIRE_original_SUBSTITUTED_B_inverse_LOG_POWER_IS_genuine_LOG_ONE_OVER_ONE_MINUS_B_x_POWER
    (period : Nat) : electionUEEInverseLogPowerSeries (electionUEEAdamsSeries period electionUEEOriginalChildRationalSeries)=
      rationalSeriesLog (rationalUnitQuotient
        (fun degree=>rationalSeriesOne degree-electionUEEAdamsSeries period electionUEEOriginalChildRationalSeries degree) rationalSeriesOne) := by
  have original:=election_UEE_ENTIRE_ZERO_CONSTANT_INTEGER_content_inverse_LOG_POWER_IS_genuine_LOG_ONE_OVER_ONE_MINUS_content
    (electionUEEOriginalAdamsChildFactorialIntegerSeries period)
    (election_UEE_ENTIRE_original_ADAMS_B_factorial_lift_HAS_DERIVED_ZERO_constant period)
  rw [election_UEE_ENTIRE_original_ADAMS_B_factorial_lift_normalizes_to_ENTIRE_substituted_B] at original
  exact original

/-- The EXACT manuscript logarithm places the substitution INSIDE
the reciprocal and established formal LOG. It equals the previously
counted Adams coefficient expression, in every order and period. -/
theorem election_UEE_ENTIRE_original_LOG_OF_ONE_OVER_ONE_MINUS_B_x_POWER_IS_complete_ADAMS_of_genuine_LOG
    (period : Nat) (positive : 0<period) :
    rationalSeriesLog (rationalUnitQuotient
      (fun degree=>rationalSeriesOne degree-electionUEEAdamsSeries period electionUEEOriginalChildRationalSeries degree) rationalSeriesOne)=
      electionUEEAdamsSeries period (rationalSeriesLog (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne)) := by
  rw [←election_UEE_ENTIRE_original_SUBSTITUTED_B_inverse_LOG_POWER_IS_genuine_LOG_ONE_OVER_ONE_MINUS_B_x_POWER,
    election_UEE_ENTIRE_ADAMS_commutes_with_COMPLETE_inverse_LOG_POWER_expansion period positive
      electionUEEOriginalChildRationalSeries election_UEE_ENTIRE_original_B_constant_coefficient_IS_ZERO,
    election_UEE_ENTIRE_genuine_original_B_inverse_LOG_POWER_expansion_IS_EXACT_formal_LOG_ONE_OVER_ONE_MINUS_B]

/-- The actual log(compose_xk B) helper computes the literal displayed
log(1/(1-B(x^k))), including its established formal LOG meaning. -/
theorem election_UEE_ENTIRE_actual_original_B_COMPOSE_then_LOG_returns_EXACT_displayed_LOG_ONE_OVER_ONE_MINUS_SUBSTITUTED_B
    (bound period : Nat) (positive : 0<period) (values : RationalPolynomial)
    (input : RationalPolynomialModels bound values electionUEEOriginalChildRationalSeries) :
    RationalPolynomialModels bound (electionUEEActualSourceLog bound (electionUEEActualSourceCompose bound period values))
      (rationalSeriesLog (rationalUnitQuotient
        (fun degree=>rationalSeriesOne degree-electionUEEAdamsSeries period electionUEEOriginalChildRationalSeries degree) rationalSeriesOne)) := by
  rw [election_UEE_ENTIRE_original_LOG_OF_ONE_OVER_ONE_MINUS_B_x_POWER_IS_complete_ADAMS_of_genuine_LOG period positive]
  exact election_UEE_ENTIRE_actual_original_B_COMPOSE_then_LOG_caller_models_genuine_complete_CYC_LOG_coefficients bound period positive values input

/-- Coefficients of the displayed unrooted OGF with substitution
literally inside log(1/(1-B(x^k))) and the complete B^2/(1-B) term. -/
def electionUEEOriginalDisplayedUnrootedTransform (rooted : RationalSeries) : RationalSeries:=
  let child:=rationalSeriesShift rooted
  fun degree=>RatPrefixSum degree (fun index=>(electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
    rationalSeriesLog (rationalUnitQuotient
      (fun mass=>rationalSeriesOne mass-electionUEEAdamsSeries (index+1) child mass) rationalSeriesOne) degree)-
    rationalSeriesProduct child (rationalSeriesProduct child
      (rationalUnitQuotient (fun mass=>rationalSeriesOne mass-child mass) rationalSeriesOne)) degree

/-- ENTIRE original unrooted graph stock satisfies the exact displayed
inside-substitution PHI/LOG formula at EVERY degree, including ZERO. -/
theorem election_UEE_ENTIRE_original_UNROOTED_GRAPH_CLASS_series_IS_EXACT_manuscript_inside_SUBSTITUTION_PHI_LOG_minus_B_SQUARED_OVER_ONE_MINUS_B :
    electionUEEOriginalNonemptyUnrootedRationalSeries=
      electionUEEOriginalDisplayedUnrootedTransform electionUEEOriginalRootedRationalSeries := by
  funext degree
  have counted:=election_UEE_ENTIRE_ALL_ORDER_original_NONEMPTY_UNROOTED_GRAPH_CLASS_count_IS_displayed_PHI_LOG_minus_B_times_B_OVER_ONE_MINUS_B degree
  change electionUEEOriginalNonemptyUnrootedRationalSeries degree=
    RatPrefixSum degree (fun index=>(electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
      rationalSeriesLog (rationalUnitQuotient
        (fun mass=>rationalSeriesOne mass-electionUEEAdamsSeries (index+1) (rationalSeriesShift electionUEEOriginalRootedRationalSeries) mass) rationalSeriesOne) degree)-
      rationalSeriesProduct (rationalSeriesShift electionUEEOriginalRootedRationalSeries)
        (rationalSeriesProduct (rationalSeriesShift electionUEEOriginalRootedRationalSeries)
          (rationalUnitQuotient (fun mass=>rationalSeriesOne mass-rationalSeriesShift electionUEEOriginalRootedRationalSeries mass) rationalSeriesOne)) degree
  rw [←election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA]
  refine counted.trans (congrArg (fun total=>total-rationalSeriesProduct electionUEEOriginalChildRationalSeries
    (rationalSeriesProduct electionUEEOriginalChildRationalSeries (rationalUnitQuotient electionUEEOriginalOneMinusChildSeries rationalSeriesOne)) degree) ?_)
  apply rat_prefix_sum_congr
  intro index within
  rw [election_UEE_ENTIRE_original_LOG_OF_ONE_OVER_ONE_MINUS_B_x_POWER_IS_complete_ADAMS_of_genuine_LOG (index+1) (Nat.zero_lt_succ _)]
  change (if index+1∣degree then _ else 0)=_*(if index+1∣degree then _ else 0)
  by_cases divides:index+1∣degree
  · rw [ite_eq_left divides,ite_eq_left divides]
  · rw [ite_eq_right divides,ite_eq_right divides,Rat.mul_zero]

/-- Both displayed equations determine the ENTIRE pair of series
among ALL rational formal series, not only integral/counting candidates. -/
theorem election_UEE_ENTIRE_original_displayed_ROOTED_and_UNROOTED_equations_HAVE_UNIQUE_ALL_ORDER_rational_solution
    (rooted unrooted : RationalSeries)
    (rootedEquation : rooted=electionUEERootedMsetSequenceOperator rooted)
    (unrootedEquation : unrooted=electionUEEOriginalDisplayedUnrootedTransform rooted) :
    rooted=electionUEEOriginalRootedRationalSeries ∧ unrooted=electionUEEOriginalNonemptyUnrootedRationalSeries := by
  have rootUnique:=election_UEE_ENTIRE_original_ROOTED_MSET_SEQUENCE_fixed_point_IS_UNIQUE_among_ALL_rational_series rooted rootedEquation
  refine ⟨rootUnique,?_⟩
  rw [rootUnique] at unrootedEquation
  exact unrootedEquation.trans election_UEE_ENTIRE_original_UNROOTED_GRAPH_CLASS_series_IS_EXACT_manuscript_inside_SUBSTITUTION_PHI_LOG_minus_B_SQUARED_OVER_ONE_MINUS_B.symm

/-- The exact original graph, independent species/class inverses,
displayed ordinary series, all-order determination and real mathematical
source/native/cache clauses of prop:uee-unlabeled in a single interface. -/
structure ElectionUEEOriginalUnlabeledCompleteCertificate : Prop where
  original_blocks : ∀ {V : Type} (vertices : FiniteListing V) {E : V→V→Prop},Loopless E→
    (ElectionOriginalUniqueEntryEdge E↔Strong E ∧
      ∀ block : ElectionActualProperSupportBlock E,∀ root : {v : V//block.val v},
        ∃ order : RootedCycleOrder (subtypeListing vertices block.val) root,
          ∀ a b : {v : V//block.val v},E a.val b.val↔cycleOrderRelation (subtypeListing vertices block.val) root order b a)
  physical_ROOTED_SET_SEQUENCE_maps : ∀ {U : Type} (vertices : FiniteListing U),
    Nonempty (LabelIso (ElectionUEEOriginalRootedGraph U) (ElectionUEEOriginalRootedSetSequenceSource vertices))
  physical_BRANCH_SEQUENCE_maps : ∀ {V : Type} (vertices : FiniteListing V) (parent : V),
    Nonempty (LabelIso (ElectionUEEOriginalRootBranchGraph V parent) (ElectionUEEParentSequenceSource vertices parent))
  physical_MARKED_CYCLE_GRAFT_maps : ∀ {V : Type} (vertices : FiniteListing V),
    Nonempty (LabelIso (ElectionUEEWholeMarkedGraftSource V) (ElectionUEEOriginalBlockMarkedGraph V))
  original_ALL_permutation_DISSYMMETRY : ∀ {V : Type} (vertices : FiniteListing V) (_root : V) (labels : LabelIso V V),
    (groupActionFixedPointListing (electionUEEOriginalUnmarkedGraphAction vertices)
      (electionUEEOriginalUnmarkedGraphListing vertices) labels).elements.length+
    (groupActionFixedPointListing (electionUEEOriginalIncidenceMarkedGraphAction vertices)
      (electionUEEOriginalIncidenceMarkedGraphListing vertices) labels).elements.length=
    (groupActionFixedPointListing (electionUEEOriginalVertexMarkedGraphAction vertices)
      (electionUEEOriginalVertexMarkedGraphListing vertices) labels).elements.length+
    (groupActionFixedPointListing (electionUEEOriginalBlockMarkedGraphAction vertices)
      (electionUEEOriginalBlockMarkedGraphListing vertices) labels).elements.length
  rooted_SET_SEQUENCE_maps : ∀ {U : Type} (vertices : FiniteListing U),
    Nonempty (LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid U))
      (Quotient (electionUEEIndependentRootedSetSequenceIsomorphismSetoid vertices)))
  rooted_MULTISET_maps : ∀ {U : Type} (vertices : FiniteListing U),
    Nonempty (LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid U))
      {multiset : ElectionUEEBranchClassMultiset//electionUEEBranchClassMultisetWeight multiset=vertices.elements.length})
  nonempty_SEQUENCE_maps : ∀ {V : Type} (vertices : FiniteListing V) (parent : V),
    Nonempty (LabelIso (Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent))
      {word : List ElectionUEERootedChildClass//word≠[] ∧
        (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length})
  proper_CYCLE_maps : ∀ {V : Type} (vertices : FiniteListing V),
    Nonempty (LabelIso (Quotient (electionUEEOriginalBlockMarkedGraphIsomorphismSetoid vertices))
      {word : ElectionUEERootedProperCyclicWordClass//electionUEERootedProperCyclicWordClassWeight word=vertices.elements.length})
  incidence_PRODUCT_maps : ∀ n,Nonempty (LabelIso
    (Quotient (electionUEEOriginalIncidenceMarkedGraphIsomorphismSetoid (finListing (n+1))))
      (ElectionUEEIndependentIncidenceProduct n))
  original_DISSYMMETRY : ∀ {V : Type} (vertices : FiniteListing V) (_root : V),
    electionUEEOriginalUnmarkedClassNumber vertices+electionUEEOriginalIncidenceMarkedClassNumber vertices=
      electionUEEOriginalVertexMarkedClassNumber vertices+electionUEEOriginalBlockMarkedClassNumber vertices
  original_EMPTY : electionUEEOriginalNonemptyUnrootedClassNumber 0=0
  original_B_EQUALS_xA : electionUEEOriginalChildRationalSeries=rationalSeriesShift electionUEEOriginalRootedRationalSeries
  original_SEQUENCE_FRACTION : electionUEEOriginalBranchRationalSeries=
    rationalSeriesProduct electionUEEOriginalChildRationalSeries
      (rationalUnitQuotient (fun n=>rationalSeriesOne n-electionUEEOriginalChildRationalSeries n) rationalSeriesOne)
  original_MSET_EQUATION : electionUEEOriginalRootedRationalSeries=rationalEulerSeries electionUEEOriginalBranchRationalSeries
  exact_inside_SUBSTITUTION_CYC_EQUATION : electionUEEOriginalNonemptyUnrootedRationalSeries=
    electionUEEOriginalDisplayedUnrootedTransform electionUEEOriginalRootedRationalSeries
  ALL_ORDER_UNIQUENESS : ∀ rooted unrooted : RationalSeries,
    rooted=electionUEERootedMsetSequenceOperator rooted→unrooted=electionUEEOriginalDisplayedUnrootedTransform rooted→
      rooted=electionUEEOriginalRootedRationalSeries ∧ unrooted=electionUEEOriginalNonemptyUnrootedRationalSeries
  actual_ASSERTED_COLD_BODY : ∀ bound,electionUEEActualSourceWholeAssertedBody bound=
    some ((List.range (bound+1)).map (fun degree=>(electionUEEOriginalNonemptyUnrootedClassNumber degree : Int)))
  actual_ALL_SHARED_HISTORIES : ∀ (_env : ElectionAVLiteralGlobalEnvironment) {Other : Type}
    (requests : List ElectionUEEPublicJoinedRequest) (request : Int),
    let state:=electionUEEPublicJoinedHistory (Other:=Other) requests
    (electionUEEPublicQuery request state).value=.ok (if request<0 then [] else electionUEEPublicOriginalTerms request.toNat) ∧
    (electionUEEPublicCountQuery request state).value=
      (if request<0 then .error (.indexError "list index out of range")
       else .ok (electionUEEOriginalNonemptyUnrootedClassNumber request.toNat : Int)) ∧
    ElectionUEEPublicJoinedModels (electionUEEPublicQuery request state).cache ∧
    (electionUEEPublicQuery request state).cache.other=state.other
  actual_EXACT_LOWER_projection : ∀ (_env : ElectionAVLiteralGlobalEnvironment) {Other : Type}
    (requests : List ElectionUEEPublicJoinedRequest),
    (electionUEEPublicJoinedHistory (Other:=Other) requests).other=
      electionAVPublicScalarJoinedHistory (Other:=Other)
        (requests.filterMap (fun request=>match request with | .lower lower=>some lower | _=>none))

/-- Complete exact ORIGINAL proposition certificate. Every species
stock is genuine, every LabelIso carries BOTH independent roundtrips,
and the actual cold computation/public mixed-runtime bridge is included. -/
theorem original_prop_uee_unlabeled_ENTIRE_exact_GRAPH_SPECIES_CLASS_count_displayed_SERIES_UNIQUENESS_and_actual_NATIVE_SHARED_RUNTIME :
    ElectionUEEOriginalUnlabeledCompleteCertificate where
  original_blocks:=by
    intro V vertices E loopless
    constructor
    · intro valid
      exact ⟨valid.1,(election_UEE_ENTIRE_ORIGINAL_unique_ENTRY_EDGE_IFF_ALL_actual_SUPPORT_BLOCKS_are_literal_directed_CYCLES vertices valid.1 loopless).mp valid⟩
    · rintro ⟨strong,blocks⟩
      exact (election_UEE_ENTIRE_ORIGINAL_unique_ENTRY_EDGE_IFF_ALL_actual_SUPPORT_BLOCKS_are_literal_directed_CYCLES vertices strong loopless).mpr blocks
  physical_ROOTED_SET_SEQUENCE_maps vertices:=⟨electionUEEOriginalRootedSetSequenceGraphLabels vertices⟩
  physical_BRANCH_SEQUENCE_maps vertices parent:=⟨electionUEEOriginalBranchSequenceLabels vertices parent⟩
  physical_MARKED_CYCLE_GRAFT_maps vertices:=⟨electionUEEDirectOriginalMarkedGraftLabels vertices⟩
  original_ALL_permutation_DISSYMMETRY:=election_UEE_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_mark_stocks_satisfy_EXACT_block_tree_DISSYMMETRY
  rooted_SET_SEQUENCE_maps vertices:=⟨electionUEEOriginalRootedSetSequenceIsomorphismClassLabels vertices⟩
  rooted_MULTISET_maps vertices:=⟨electionUEEOriginalRootedMultisetLabels vertices⟩
  nonempty_SEQUENCE_maps vertices parent:=⟨electionUEEOriginalBranchWeightedWordLabels vertices parent⟩
  proper_CYCLE_maps vertices:=⟨electionUEEOriginalProperBlockCyclicWordClassLabels vertices⟩
  incidence_PRODUCT_maps n:=⟨electionUEEOriginalIncidenceIndependentProductClassLabels n⟩
  original_DISSYMMETRY:=election_UEE_ENTIRE_ALL_original_NONEMPTY_GRAPH_ISOMORPHISM_CLASS_counts_satisfy_exact_DISSYMMETRY
  original_EMPTY:=election_UEE_ENTIRE_original_NONEMPTY_UNROOTED_species_ZERO_population_count_IS_ZERO
  original_B_EQUALS_xA:=election_UEE_ENTIRE_actual_original_ROOTED_CHILD_rational_class_count_IS_B_EQUALS_xA
  original_SEQUENCE_FRACTION:=election_UEE_ENTIRE_original_BRANCH_series_IS_literal_B_TIMES_ONE_over_ONE_MINUS_B
  original_MSET_EQUATION:=election_UEE_ENTIRE_original_ROOTED_graph_count_series_IS_actual_EULER_exp_ADAMS_of_original_BRANCH_series
  exact_inside_SUBSTITUTION_CYC_EQUATION:=election_UEE_ENTIRE_original_UNROOTED_GRAPH_CLASS_series_IS_EXACT_manuscript_inside_SUBSTITUTION_PHI_LOG_minus_B_SQUARED_OVER_ONE_MINUS_B
  ALL_ORDER_UNIQUENESS:=election_UEE_ENTIRE_original_displayed_ROOTED_and_UNROOTED_equations_HAVE_UNIQUE_ALL_ORDER_rational_solution
  actual_ASSERTED_COLD_BODY:=election_UEE_ENTIRE_actual_WHOLE_SOURCE_ASSERTED_BODY_succeeds_and_returns_ENTIRE_original_U_count_VECTOR
  actual_ALL_SHARED_HISTORIES:=election_UEE_ENTIRE_after_EVERY_actual_COLD_SHARED_HISTORY_ALL_INTEGER_SEQUENCE_COUNT_original_counts_errors_and_same_lower_state
  actual_EXACT_LOWER_projection:=election_UEE_ENTIRE_EVERY_actual_MIXED_HISTORY_has_EXACT_existing_lower_HISTORY_projection

end


section
open Classical

/-- Exactly the six original public families; election mode/loop flags
are retained independently, with no change to any physical graph stock. -/
inductive ElectionUnlabeledPublicFamily where
  | election (mode : ElectionSCCSourceMode) (loops : Bool)
  | allValid
  | uee

def electionUnlabeledPublicFamilyLiteral : ElectionUnlabeledPublicFamily→String
  | .election .every false=>"every"
  | .election .every true=>"every_loops"
  | .election .some false=>"some"
  | .election .some true=>"some_loops"
  | .allValid=>"all_valid"
  | .uee=>"uee"

def electionUnlabeledPublicFamilyParse (family : String) : Option ElectionUnlabeledPublicFamily:=
  if family="uee" then some .uee else if family="all_valid" then some .allValid else
  if family="every" then some (.election .every false) else
  if family="every_loops" then some (.election .every true) else
  if family="some" then some (.election .some false) else
  if family="some_loops" then some (.election .some true) else none

theorem election_PROGRAM_ENTIRE_six_literal_FAMILY_branches_PARSE_exact_original_modes_and_loop_flags
    (family : ElectionUnlabeledPublicFamily) :
    electionUnlabeledPublicFamilyParse (electionUnlabeledPublicFamilyLiteral family)=some family := by
  cases family with
  | election mode loops=>cases mode <;> cases loops <;> rfl
  | allValid=>rfl
  | uee=>rfl

inductive ElectionUnlabeledPublicError where
  | valueError (payload : String)
  | scalar (error : ElectionAVPublicScalarError)
  | burnside (error : ElectionAVPublicBurnsideError)

structure ElectionUnlabeledPublicReply (Other Value : Type) where
  cache : ElectionUEEPublicJoinedState Other
  value : Option (Except ElectionUnlabeledPublicError Value)

def electionUnlabeledPublicScalarResult {Value : Type} :
    Except ElectionAVPublicScalarError Value→Except ElectionUnlabeledPublicError Value
  | .error error=>.error (.scalar error)
  | .ok value=>.ok value

def electionUnlabeledPublicBurnsideResult : Except ElectionAVPublicBurnsideError Int→Except ElectionUnlabeledPublicError Int
  | .error error=>.error (.burnside error)
  | .ok value=>.ok value

/-- Original count stocks on positive populations, with the literal
public dispatcher zero guard (=ONE) explicitly separate from strong U[0]. -/
noncomputable def electionUnlabeledPublicOriginalCount (family : ElectionUnlabeledPublicFamily) (bound : Nat) : Nat:=
  if bound=0 then 1 else match family with
  | .election mode loops=>electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops
  | .allValid=>electionAVPublicScalarTermCount bound
  | .uee=>electionUEEOriginalNonemptyUnrootedClassNumber bound

/-- Exact lifting of the SAME shared PARTS/equivariant public query;
both independent strong terms dictionaries retain all their contents. -/
noncomputable def electionUnlabeledPublicEquivariantQuery {Other : Type} (mode : ElectionSCCSourceMode)
    (bound : Nat) (loops : Bool) (state : ElectionUEEPublicJoinedState Other) : ElectionUnlabeledPublicReply Other Int:=
  let reply:=electionPartsGlobalPublicQuery mode bound loops state.other.other
  ⟨{state with other:={state.other with other:=reply.cache}},reply.value.map electionUnlabeledPublicBurnsideResult⟩

/-- On a negative equivariant request, actual signed PARTS is queried
before factorial(n) raises. The returned PARTS cache is retained. -/
def electionUnlabeledPublicNegativeEquivariant {Other : Type} (request : Int)
    (state : ElectionUEEPublicJoinedState Other) : ElectionUnlabeledPublicReply Other Int:=
  let parts:=electionCFGPartsQuery request state.other.other
  ⟨{state with other:={state.other with other:=parts.snd}},
    some (.error (.valueError "factorial() not defined for negative values"))⟩

noncomputable def electionUnlabeledPublicSelectedQuery {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) : ElectionUnlabeledPublicReply Other Int:=
  if request=0 then ⟨state,some (.ok 1)⟩ else match family with
  | .election mode loops=>if request<0 then electionUnlabeledPublicNegativeEquivariant request state
    else electionUnlabeledPublicEquivariantQuery mode request.toNat loops state
  | .allValid=>
    let reply:=electionAVPublicScalarCountQuery request state.other
    ⟨{state with other:=reply.cache},some (electionUnlabeledPublicScalarResult reply.value)⟩
  | .uee=>
    let reply:=electionUEEPublicCountQuery request state
    ⟨reply.cache,some (electionUnlabeledPublicScalarResult reply.value)⟩

/-- Literal count_nonisomorphic_by_burnside: ZERO returns ONE before
any family test; the exact original string is the unknown-family payload. -/
noncomputable def electionUnlabeledPublicBurnsideQuery {Other : Type} (request : Int) (family : String)
    (state : ElectionUEEPublicJoinedState Other) : ElectionUnlabeledPublicReply Other Int:=
  if request=0 then ⟨state,some (.ok 1)⟩ else
    match electionUnlabeledPublicFamilyParse family with
    | none=>⟨state,some (.error (.valueError family))⟩
    | some selected=>electionUnlabeledPublicSelectedQuery selected request state

theorem election_PROGRAM_ENTIRE_actual_BURNSIDE_ZERO_returns_ONE_before_FAMILY_selection_or_ANY_state_effect
    {Other : Type} (family : String) (state : ElectionUEEPublicJoinedState Other) :
    electionUnlabeledPublicBurnsideQuery 0 family state=⟨state,some (.ok 1)⟩ := by
  rw [electionUnlabeledPublicBurnsideQuery,ite_eq_left rfl]

theorem election_PROGRAM_ENTIRE_actual_BURNSIDE_UNKNOWN_nonzero_FAMILY_raises_exact_ValueError_without_state_effect
    {Other : Type} (request : Int) (nonzero : request≠0) (family : String)
    (unknown : electionUnlabeledPublicFamilyParse family=none) (state : ElectionUEEPublicJoinedState Other) :
    electionUnlabeledPublicBurnsideQuery request family state=⟨state,some (.error (.valueError family))⟩ := by
  rw [electionUnlabeledPublicBurnsideQuery,ite_eq_right nonzero,unknown]

theorem election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query
    {Other : Type} (family : ElectionUnlabeledPublicFamily) (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    electionUnlabeledPublicBurnsideQuery request (electionUnlabeledPublicFamilyLiteral family) state=
      electionUnlabeledPublicSelectedQuery family request state := by
  by_cases zero:request=0
  · rw [zero,electionUnlabeledPublicBurnsideQuery,ite_eq_left rfl,electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_left rfl]
  · rw [electionUnlabeledPublicBurnsideQuery,ite_eq_right zero,
      election_PROGRAM_ENTIRE_six_literal_FAMILY_branches_PARSE_exact_original_modes_and_loop_flags]

theorem election_PROGRAM_ENTIRE_actual_SHARED_equivariant_QUERY_counts_original_graphs_and_preserves_BOTH_strong_terms_dictionaries
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).value=
      some (.ok (electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache ∧
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache.terms=state.terms ∧
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache.other.terms=state.other.terms := by
  have actual:=election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD
    mode bound loops state.other.other models.2.2
  refine ⟨?_,⟨models.1,models.2.1,actual.2.1⟩,rfl,rfl⟩
  change Option.map _ _=_
  rw [actual.1]
  rfl

theorem election_PROGRAM_ENTIRE_actual_NEGATIVE_equivariant_PARTS_cache_effect_and_factorial_ERROR_preserve_ALL_models
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicNegativeEquivariant request state).value=
      some (.error (.valueError "factorial() not defined for negative values")) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicNegativeEquivariant request state).cache ∧
    (electionUnlabeledPublicNegativeEquivariant request state).cache.other.other.native=state.other.other.native ∧
    (electionUnlabeledPublicNegativeEquivariant request state).cache.other.other.parts request=some [] := by
  have parts:=election_CFG_PARTS_ENTIRE_actual_QUERY_returns_complete_source_tuple_STORES_raw_key_and_preserves_native_state_ALL_models_and_immediate_hit
    request state.other.other models.2.2.2
  have empty:electionCFGPartsCanonical request=[]:=by rw [electionCFGPartsCanonical,ite_eq_left negative]
  have lower:ElectionCFGGlobalModels (electionCFGPartsQuery request state.other.other).snd:=by
    refine ⟨?_,parts.2.1⟩
    rw [parts.2.2.1]
    exact models.2.2.1
  refine ⟨rfl,⟨models.1,models.2.1,lower⟩,parts.2.2.1,?_⟩
  exact parts.2.2.2.1.trans (congrArg some (parts.1.trans empty))

theorem election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (bound : Nat) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicSelectedQuery family (bound:Int) state).value=
      some (.ok (electionUnlabeledPublicOriginalCount family bound : Int)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSelectedQuery family (bound:Int) state).cache := by
  by_cases zero:bound=0
  · subst bound
    rw [electionUnlabeledPublicSelectedQuery.eq_def,electionUnlabeledPublicOriginalCount.eq_def]
    simp only [Int.natCast_zero,ite_true]
    exact ⟨rfl,models⟩
  · have nonzero:(bound:Int)≠0:=by omega
    rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right nonzero,electionUnlabeledPublicOriginalCount.eq_def,ite_eq_right zero]
    cases family with
    | election mode loops=>
      dsimp only
      rw [ite_eq_right (by omega : ¬(bound:Int)<0),Int.toNat_natCast]
      have actual:=election_PROGRAM_ENTIRE_actual_SHARED_equivariant_QUERY_counts_original_graphs_and_preserves_BOTH_strong_terms_dictionaries mode bound loops state models
      exact ⟨actual.1,actual.2.1⟩
    | allValid=>
      have sequence:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
        env bound (by omega) state.other models.2.1
      have count:=election_AV_public_terms_ENTIRE_actual_count_WRAPPER_positive_index_RETURNS_original_GRAPH_orbit_count env bound (by omega) state.other models.2.1
      refine ⟨?_,⟨models.1,sequence.2.1,?_⟩⟩
      · change some (electionUnlabeledPublicScalarResult _)=_
        rw [count]
        change some (Except.ok (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing bound) : Int) : Except ElectionUnlabeledPublicError Int)=
          some (.ok (electionAVPublicScalarTermCount bound : Int))
        rw [electionAVPublicScalarTermCount,ite_eq_right zero]
      · change ElectionCFGGlobalModels (electionAVPublicScalarQuery (bound:Int) state.other).cache.other
        rw [sequence.2.2];exact models.2.2
    | uee=>
      have sequence:=election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals bound state models.1
      have count:=election_UEE_ENTIRE_public_actual_COUNT_wrapper_EVERY_nonnegative_index_returns_original_GRAPH_CLASS_count bound state models.1
      refine ⟨?_,⟨sequence.2.1,?_⟩⟩
      · change some (electionUnlabeledPublicScalarResult _)=_
        rw [count]
        rfl
      · change ElectionAVPublicScalarJoinedModels (electionUEEPublicQuery (bound:Int) state).cache.other
        rw [sequence.2.2];exact models.2

theorem election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSelectedQuery family request state).cache := by
  by_cases negative:request<0
  · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right (by omega : request≠0)]
    cases family with
    | election mode loops=>
      dsimp only
      rw [ite_eq_left negative]
      exact (election_PROGRAM_ENTIRE_actual_NEGATIVE_equivariant_PARTS_cache_effect_and_factorial_ERROR_preserve_ALL_models request negative state models).2.1
    | allValid=>
      rw [election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change request negative state.other]
      exact models
    | uee=>
      rw [election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change request negative state]
      exact models
  · have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
    rw [←natural]
    exact (election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models env family request.toNat state models).2

def electionUnlabeledPublicSequenceName : ElectionUnlabeledPublicFamily→String
  | .election .some false=>"unlabeled_reducible_digraphs_some"
  | .election .every false=>"unlabeled_reducible_digraphs_every"
  | .election .some true=>"unlabeled_reducible_digraphs_some_loops"
  | .election .every true=>"unlabeled_reducible_digraphs_every_loops"
  | .allValid=>"unlabeled_strong_all_valid"
  | .uee=>"unlabeled_strong_uee"

def electionUnlabeledPublicSequenceParse (name : String) : Option ElectionUnlabeledPublicFamily:=
  if name="unlabeled_reducible_digraphs_some" then some (.election .some false) else
  if name="unlabeled_reducible_digraphs_every" then some (.election .every false) else
  if name="unlabeled_reducible_digraphs_some_loops" then some (.election .some true) else
  if name="unlabeled_reducible_digraphs_every_loops" then some (.election .every true) else
  if name="unlabeled_strong_all_valid" then some .allValid else
  if name="unlabeled_strong_uee" then some .uee else none

theorem election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary
    (family : ElectionUnlabeledPublicFamily) :
    electionUnlabeledPublicSequenceParse (electionUnlabeledPublicSequenceName family)=some family := by
  cases family with
  | election mode loops=>cases mode <;> cases loops <;> rfl
  | allValid=>rfl
  | uee=>rfl

noncomputable def electionUnlabeledPublicOriginalPositiveTerms (family : ElectionUnlabeledPublicFamily) (bound : Nat) : List Int:=
  (List.range' 1 bound).map (fun degree=>(electionUnlabeledPublicOriginalCount family degree : Int))

/-- Sequential tuple-generator evaluation. Each next degree consumes
the SAME global cache returned by the preceding actual dispatcher call;
failures retain every earlier cache effect and stop the remaining calls. -/
noncomputable def electionUnlabeledPublicSequenceLoop {Other : Type} (family : ElectionUnlabeledPublicFamily) :
    List Nat→ElectionUEEPublicJoinedState Other→ElectionUnlabeledPublicReply Other (List Int)
  | [],state=>⟨state,some (.ok [])⟩
  | degree::rest,state=>
    let child:=electionUnlabeledPublicBurnsideQuery (degree:Int) (electionUnlabeledPublicFamilyLiteral family) state
    match child.value with
    | none=>⟨child.cache,none⟩
    | some (.error error)=>⟨child.cache,some (.error error)⟩
    | some (.ok value)=>
      let later:=electionUnlabeledPublicSequenceLoop family rest child.cache
      ⟨later.cache,later.value.map (Except.map (fun values=>value::values))⟩

/-- The all-valid shortcut calls the actual closed SEQUENCE once and
returns its [1:] slice as a tuple-value list, retaining its SAME cache. -/
def electionUnlabeledPublicAllValidSequence {Other : Type} (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    ElectionUnlabeledPublicReply Other (List Int):=
  let reply:=electionAVPublicScalarQuery request state.other
  ⟨{state with other:=reply.cache},some (electionUnlabeledPublicScalarResult (reply.value.map (fun values=>values.drop 1)))⟩

/-- Literal modes[name] lookup/error precedes nmax<1. For all-valid,
one sequence call is used; all other families execute the positive range
of dispatcher calls in the supplied original order. -/
noncomputable def electionUnlabeledPublicSequenceQuery {Other : Type} (name : String) (request : Int)
    (state : ElectionUEEPublicJoinedState Other) : ElectionUnlabeledPublicReply Other (List Int):=
  match electionUnlabeledPublicSequenceParse name with
  | none=>⟨state,some (.error (.valueError ("unknown unlabeled election sequence: "++name)))⟩
  | some family=>if request<1 then ⟨state,some (.ok [])⟩ else
    match family with
    | .allValid=>electionUnlabeledPublicAllValidSequence request state
    | _=>electionUnlabeledPublicSequenceLoop family (List.range' 1 request.toNat) state

theorem election_PROGRAM_ENTIRE_actual_SEQUENCE_UNKNOWN_name_raises_exact_ValueError_BEFORE_empty_range_guard
    {Other : Type} (name : String) (unknown : electionUnlabeledPublicSequenceParse name=none)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    electionUnlabeledPublicSequenceQuery name request state=
      ⟨state,some (.error (.valueError ("unknown unlabeled election sequence: "++name)))⟩ := by
  rw [electionUnlabeledPublicSequenceQuery,unknown]

theorem election_PROGRAM_ENTIRE_actual_SEQUENCE_known_name_NONPOSITIVE_cutoff_returns_EMPTY_tuple_without_ANY_cache_effect
    {Other : Type} (family : ElectionUnlabeledPublicFamily) (request : Int) (empty : request<1)
    (state : ElectionUEEPublicJoinedState Other) :
    electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) request state=⟨state,some (.ok [])⟩ := by
  rw [electionUnlabeledPublicSequenceQuery,election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary]
  dsimp only
  rw [ite_eq_left empty]

theorem election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (degrees : List Nat) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicSequenceLoop family degrees state).value=
      some (.ok (degrees.map (fun degree=>(electionUnlabeledPublicOriginalCount family degree : Int)))) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSequenceLoop family degrees state).cache := by
  induction degrees generalizing state with
  | nil=>exact ⟨rfl,models⟩
  | cons degree rest ih=>
    have child:=election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models env family degree state models
    rw [←election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query family (degree:Int) state] at child
    have later:=ih _ child.2
    rw [electionUnlabeledPublicSequenceLoop,child.1]
    exact ⟨congrArg (fun value=>value.map (Except.map (fun values=>(electionUnlabeledPublicOriginalCount family degree : Int)::values))) later.1,later.2⟩

theorem election_PROGRAM_ENTIRE_actual_ALL_VALID_positive_SLICE_IS_complete_original_positive_count_tuple
    (bound : Nat) : (electionAVPublicScalarOriginalTerms bound).drop 1=
      electionUnlabeledPublicOriginalPositiveTerms .allValid bound := by
  apply List.ext_getElem
  · simp only [List.length_drop,election_AV_public_terms_ENTIRE_original_terms_exact_length,
      electionUnlabeledPublicOriginalPositiveTerms,List.length_map,List.length_range']
    omega
  · intro degree left right
    rw [List.getElem_drop]
    simp only [electionAVPublicScalarOriginalTerms,List.getElem_ofFn,
      electionUnlabeledPublicOriginalPositiveTerms,List.range'_eq_map_range,List.getElem_map,List.getElem_range]
    change (electionAVPublicScalarTermCount (1+degree) : Int)=
      (electionUnlabeledPublicOriginalCount .allValid (1+degree) : Int)
    rw [electionUnlabeledPublicOriginalCount,ite_eq_right (by omega : 1+degree≠0)]

theorem election_PROGRAM_ENTIRE_actual_ALL_VALID_one_CLOSED_SEQUENCE_call_SLICE_counts_ALL_positive_orders_and_preserves_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (bound : Nat) (positive : 0<bound)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicAllValidSequence (bound:Int) state).value=
      some (.ok (electionUnlabeledPublicOriginalPositiveTerms .allValid bound)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicAllValidSequence (bound:Int) state).cache := by
  have actual:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
    env bound positive state.other models.2.1
  refine ⟨?_,⟨models.1,actual.2.1,?_⟩⟩
  · change some (electionUnlabeledPublicScalarResult (Except.map _ _))=_
    rw [actual.1]
    change some (Except.ok ((electionAVPublicScalarOriginalTerms bound).drop 1) : Except ElectionUnlabeledPublicError (List Int))=_
    rw [election_PROGRAM_ENTIRE_actual_ALL_VALID_positive_SLICE_IS_complete_original_positive_count_tuple]
  · change ElectionCFGGlobalModels (electionAVPublicScalarQuery (bound:Int) state.other).cache.other
    rw [actual.2.2];exact models.2.2

/-- ENTIRE original sequence frontend at EVERY integer cutoff, ALL
six names, from the actual shared state: tuple values and every cache
effect follow the exact special-case versus generator source schedule. -/
theorem election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) request state).value=
      some (.ok (if request<1 then [] else electionUnlabeledPublicOriginalPositiveTerms family request.toNat)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) request state).cache := by
  by_cases empty:request<1
  · rw [election_PROGRAM_ENTIRE_actual_SEQUENCE_known_name_NONPOSITIVE_cutoff_returns_EMPTY_tuple_without_ANY_cache_effect family request empty state,ite_eq_left empty]
    exact ⟨rfl,models⟩
  · rw [ite_eq_right empty,electionUnlabeledPublicSequenceQuery,
      election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary]
    dsimp only
    rw [ite_eq_right empty]
    cases family with
    | election mode loops=>
      exact election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models env (.election mode loops) (List.range' 1 request.toNat) state models
    | uee=>
      exact election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models env .uee (List.range' 1 request.toNat) state models
    | allValid=>
      have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
      rw [←natural]
      simpa only [Int.toNat_natCast] using election_PROGRAM_ENTIRE_actual_ALL_VALID_one_CLOSED_SEQUENCE_call_SLICE_counts_ALL_positive_orders_and_preserves_SHARED_models env request.toNat (by omega) state models

theorem election_PROGRAM_ENTIRE_actual_BURNSIDE_EVERY_family_STRING_and_INTEGER_request_preserves_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : String) (request : Int)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicBurnsideQuery request family state).cache := by
  rw [electionUnlabeledPublicBurnsideQuery]
  by_cases zero:request=0
  · rw [ite_eq_left zero];exact models
  · rw [ite_eq_right zero]
    cases electionUnlabeledPublicFamilyParse family with
    | none=>exact models
    | some selected=>exact election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models env selected request state models

theorem election_PROGRAM_ENTIRE_actual_SEQUENCE_EVERY_name_STRING_and_INTEGER_cutoff_preserves_SHARED_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (name : String) (request : Int)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSequenceQuery name request state).cache := by
  cases found:electionUnlabeledPublicSequenceParse name with
  | none=>rw [electionUnlabeledPublicSequenceQuery,found];exact models
  | some family=>
    have canonical:=election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models env family request state models
    rw [electionUnlabeledPublicSequenceQuery,election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary] at canonical
    rw [electionUnlabeledPublicSequenceQuery,found]
    exact canonical.2

inductive ElectionUnlabeledPublicRequest where
  | lower (request : ElectionUEEPublicJoinedRequest)
  | burnside (request : Int) (family : String)
  | sequence (name : String) (request : Int)

noncomputable def electionUnlabeledPublicStep {Other : Type} (state : ElectionUEEPublicJoinedState Other) :
    ElectionUnlabeledPublicRequest→ElectionUEEPublicJoinedState Other
  | .lower request=>electionUEEPublicJoinedStep state request
  | .burnside request family=>(electionUnlabeledPublicBurnsideQuery request family state).cache
  | .sequence name request=>(electionUnlabeledPublicSequenceQuery name request state).cache

theorem election_PROGRAM_ENTIRE_actual_PUBLIC_dispatcher_SEQUENCE_and_ALL_existing_lower_requests_preserve_ONE_complete_SHARED_runtime
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedModels state) (request : ElectionUnlabeledPublicRequest) :
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicStep state request) := by
  cases request with
  | lower request=>exact election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models env state models request
  | burnside request family=>exact election_PROGRAM_ENTIRE_actual_BURNSIDE_EVERY_family_STRING_and_INTEGER_request_preserves_SHARED_models env family request state models
  | sequence name request=>exact election_PROGRAM_ENTIRE_actual_SEQUENCE_EVERY_name_STRING_and_INTEGER_cutoff_preserves_SHARED_models env name request state models

noncomputable def electionUnlabeledPublicHistory {Other : Type} (requests : List ElectionUnlabeledPublicRequest) : ElectionUEEPublicJoinedState Other:=
  requests.foldl electionUnlabeledPublicStep electionUEEPublicJoinedCold

theorem election_PROGRAM_ENTIRE_EVERY_actual_COLD_PUBLIC_frontend_and_ALL_lower_MIXED_HISTORY_DERIVES_complete_SHARED_cache_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUnlabeledPublicRequest) :
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicHistory (Other:=Other) requests) := by
  have loop:∀ (requests : List ElectionUnlabeledPublicRequest) (state : ElectionUEEPublicJoinedState Other),
      ElectionUEEPublicJoinedModels state→ElectionUEEPublicJoinedModels (requests.foldl electionUnlabeledPublicStep state):=by
    intro requests
    induction requests with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_PROGRAM_ENTIRE_actual_PUBLIC_dispatcher_SEQUENCE_and_ALL_existing_lower_requests_preserve_ONE_complete_SHARED_runtime env state models request)
  exact loop requests electionUEEPublicJoinedCold
    (election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models env (Other:=Other) [])

/-- END-TO-END all SIX actual public frontends after EVERY cold
shared history, without a supplied graph count or cache-content premise. -/
theorem election_PROGRAM_ENTIRE_AFTER_EVERY_COLD_SHARED_HISTORY_all_SIX_BURNSIDE_and_SEQUENCE_frontends_return_original_GRAPH_counts
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUnlabeledPublicRequest)
    (family : ElectionUnlabeledPublicFamily) (bound : Nat) (cutoff : Int) :
    let state:=electionUnlabeledPublicHistory (Other:=Other) requests
    (electionUnlabeledPublicBurnsideQuery (bound:Int) (electionUnlabeledPublicFamilyLiteral family) state).value=
      some (.ok (electionUnlabeledPublicOriginalCount family bound : Int)) ∧
    (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).value=
      some (.ok (if cutoff<1 then [] else electionUnlabeledPublicOriginalPositiveTerms family cutoff.toNat)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicBurnsideQuery (bound:Int) (electionUnlabeledPublicFamilyLiteral family) state).cache ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).cache := by
  dsimp only
  let state:=electionUnlabeledPublicHistory (Other:=Other) requests
  have models:=election_PROGRAM_ENTIRE_EVERY_actual_COLD_PUBLIC_frontend_and_ALL_lower_MIXED_HISTORY_DERIVES_complete_SHARED_cache_models env (Other:=Other) requests
  have count:=election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models env family bound state models
  have sequence:=election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models env family cutoff state models
  rw [election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query]
  exact ⟨count.1,sequence.1,count.2,sequence.2⟩

noncomputable def electionUnlabeledPublicExpectedSignedResult (family : ElectionUnlabeledPublicFamily) (request : Int) :
    Except ElectionUnlabeledPublicError Int:=
  if request=0 then .ok 1 else if request<0 then match family with
    | .election _ _=>.error (.valueError "factorial() not defined for negative values")
    | _=>.error (.scalar (.indexError "list index out of range"))
  else .ok (electionUnlabeledPublicOriginalCount family request.toNat : Int)

/-- ALL signed dispatcher results, with the original ZERO-before-family
convention and exact distinct negative source exceptions. Cache effects
still follow the real PARTS versus strong-sequence branches above. -/
theorem election_PROGRAM_ENTIRE_actual_selected_BURNSIDE_EVERY_INTEGER_has_exact_original_count_or_source_EXCEPTION
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedModels state) :
    (electionUnlabeledPublicSelectedQuery family request state).value=
      some (electionUnlabeledPublicExpectedSignedResult family request) := by
  by_cases zero:request=0
  · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_left zero,
      electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_left zero]
  · by_cases negative:request<0
    · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right zero,
        electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_right zero,ite_eq_left negative]
      cases family with
      | election mode loops=>
        dsimp only
        rw [ite_eq_left negative]
        rfl
      | allValid=>
        rw [election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change request negative state.other]
        rfl
      | uee=>
        rw [election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change request negative state]
        rfl
    · rw [electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_right zero,ite_eq_right negative]
      have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
      rw [←natural]
      simpa only [Int.toNat_natCast] using
        (election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models env family request.toNat state models).1

theorem election_PROGRAM_ENTIRE_AFTER_EVERY_actual_COLD_SHARED_HISTORY_all_SIX_PUBLIC_SIGNED_results_errors_and_SEQUENCE_prefixes
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUnlabeledPublicRequest)
    (family : ElectionUnlabeledPublicFamily) (request cutoff : Int) :
    let state:=electionUnlabeledPublicHistory (Other:=Other) requests
    (electionUnlabeledPublicBurnsideQuery request (electionUnlabeledPublicFamilyLiteral family) state).value=
      some (electionUnlabeledPublicExpectedSignedResult family request) ∧
    (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).value=
      some (.ok (if cutoff<1 then [] else electionUnlabeledPublicOriginalPositiveTerms family cutoff.toNat)) ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicBurnsideQuery request (electionUnlabeledPublicFamilyLiteral family) state).cache ∧
    ElectionUEEPublicJoinedModels (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).cache := by
  dsimp only
  let state:=electionUnlabeledPublicHistory (Other:=Other) requests
  have models:=election_PROGRAM_ENTIRE_EVERY_actual_COLD_PUBLIC_frontend_and_ALL_lower_MIXED_HISTORY_DERIVES_complete_SHARED_cache_models env (Other:=Other) requests
  have sequence:=election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models env family cutoff state models
  rw [election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query]
  exact ⟨election_PROGRAM_ENTIRE_actual_selected_BURNSIDE_EVERY_INTEGER_has_exact_original_count_or_source_EXCEPTION env family request state models,
    sequence.1,election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models env family request state models,sequence.2⟩

end


-- FR1233: literal rooted-cycle compose memo recursion and whole-body/shared-cache join. Signed enclosing cutoff remains OPEN.

def electionRootedComposeMemoGet {K V : Type} [DecidableEq K] (key : K) : List (K × V) → Option V
  | [] => none
  | entry::rest => if entry.1=key then some entry.2 else electionRootedComposeMemoGet key rest

/-- Assignment preserves the dictionary's existing item order; new keys
are appended. Neither local memo dictionary is enumerated by compose. -/
def electionRootedComposeMemoPut {K V : Type} [DecidableEq K] (key : K) (value : V) : List (K × V) → List (K × V)
  | [] => [(key,value)]
  | entry::rest => if entry.1=key then (key,value)::rest else entry::electionRootedComposeMemoPut key value rest

theorem election_rooted_compose_MEMO_assignment_exact_get {K V : Type} [DecidableEq K]
    (key query : K) (value : V) (items : List (K × V)) :
    electionRootedComposeMemoGet query (electionRootedComposeMemoPut key value items)=
      if key=query then some value else electionRootedComposeMemoGet query items := by
  induction items with
  | nil => simp [electionRootedComposeMemoPut,electionRootedComposeMemoGet]
  | cons entry rest ih =>
    by_cases same:entry.1=key
    · subst key
      by_cases target:entry.1=query <;> simp [electionRootedComposeMemoPut,electionRootedComposeMemoGet,target]
    · by_cases target:entry.1=query
      · have different:key≠query:=by intro eq;exact same (target.trans eq.symm)
        simp [electionRootedComposeMemoPut,electionRootedComposeMemoGet,target,different,Ne.symm different]
      · simp [electionRootedComposeMemoPut,electionRootedComposeMemoGet,same,target,ih]

def ElectionRootedComposeMemoModels {K V : Type} [DecidableEq K] (ideal : K→V) (items : List (K × V)) : Prop :=
  ∀ key value,electionRootedComposeMemoGet key items=some value → value=ideal key

def ElectionRootedComposeMemoExtends {K V : Type} [DecidableEq K] (before after : List (K × V)) : Prop :=
  ∀ key value,electionRootedComposeMemoGet key before=some value → electionRootedComposeMemoGet key after=some value

theorem election_rooted_compose_MEMO_assignment_preserves_models_and_ALL_old_entries {K V : Type} [DecidableEq K]
    (ideal : K→V) (items : List (K × V)) (models : ElectionRootedComposeMemoModels ideal items) (key : K) :
    ElectionRootedComposeMemoModels ideal (electionRootedComposeMemoPut key (ideal key) items) ∧
    ElectionRootedComposeMemoExtends items (electionRootedComposeMemoPut key (ideal key) items) := by
  constructor
  · intro query value found
    rw [election_rooted_compose_MEMO_assignment_exact_get] at found
    by_cases same:key=query
    · rw [ite_eq_left same] at found
      exact (Option.some.inj found).symm.trans (congrArg ideal same)
    · rw [ite_eq_right same] at found
      exact models query value found
  · intro query value found
    rw [election_rooted_compose_MEMO_assignment_exact_get]
    by_cases same:key=query
    · rw [ite_eq_left same,same,←models query value found]
    · rw [ite_eq_right same];exact found

structure ElectionRootedComposeMemoState where
  powers : List (Nat × ElectionRationalCycleTable)
  products : List (List Nat × ElectionRationalCycleTable)

def ElectionRootedComposeMemoStateModels (bound : Nat) (inner : ElectionRationalCycleTable)
    (state : ElectionRootedComposeMemoState) : Prop :=
  electionRootedComposeMemoGet [] state.products=some electionRationalCycleOne ∧
  ElectionRootedComposeMemoModels (electionRationalCycleAdams bound inner) state.powers ∧
  ElectionRootedComposeMemoModels (electionRationalCyclePrefixProduct bound inner) state.products

def ElectionRootedComposeMemoStateExtends (before after : ElectionRootedComposeMemoState) : Prop :=
  ElectionRootedComposeMemoExtends before.powers after.powers ∧
  ElectionRootedComposeMemoExtends before.products after.products

def electionRootedComposeMemoCold : ElectionRootedComposeMemoState := ⟨[],[([],electionRationalCycleOne)]⟩

theorem election_rooted_compose_MEMO_literal_empty_initialization (bound : Nat) (inner : ElectionRationalCycleTable) :
    ElectionRootedComposeMemoStateModels bound inner electionRootedComposeMemoCold := by
  refine ⟨rfl,?_,?_⟩
  · intro key value found;cases found
  · intro key value found
    by_cases empty:key=[]
    · subst key
      have same:some electionRationalCycleOne=some value:=found
      exact (Option.some.inj same).symm
    · have different:([]:List Nat)≠key:=Ne.symm empty
      simp [electionRootedComposeMemoCold,electionRootedComposeMemoGet,different] at found

/-- The source checks powers[i] BEFORE recursively requesting the stem. -/
def electionRootedComposeMemoEnsurePower (bound : Nat) (inner : ElectionRationalCycleTable)
    (period : Nat) (state : ElectionRootedComposeMemoState) : ElectionRootedComposeMemoState :=
  match electionRootedComposeMemoGet period state.powers with
  | some _ => state
  | none => {state with powers:=electionRootedComposeMemoPut period (electionRationalCycleAdams bound inner period) state.powers}

theorem election_rooted_compose_MEMO_actual_POWER_hit_or_write_preserves_models_and_entries
    (bound : Nat) (inner : ElectionRationalCycleTable) (period : Nat) (state : ElectionRootedComposeMemoState)
    (models : ElectionRootedComposeMemoStateModels bound inner state) :
    ElectionRootedComposeMemoStateModels bound inner (electionRootedComposeMemoEnsurePower bound inner period state) ∧
    ElectionRootedComposeMemoStateExtends state (electionRootedComposeMemoEnsurePower bound inner period state) ∧
    electionRootedComposeMemoGet period (electionRootedComposeMemoEnsurePower bound inner period state).powers=
      some (electionRationalCycleAdams bound inner period) := by
  cases found:electionRootedComposeMemoGet period state.powers with
  | some value =>
    have correct:=models.2.1 period value found
    simp only [electionRootedComposeMemoEnsurePower,found]
    exact ⟨models,⟨fun _ _ h=>h,fun _ _ h=>h⟩,congrArg some correct⟩
  | none =>
    have write:=election_rooted_compose_MEMO_assignment_preserves_models_and_ALL_old_entries
      (electionRationalCycleAdams bound inner) state.powers models.2.1 period
    simp only [electionRootedComposeMemoEnsurePower,found]
    exact ⟨⟨models.1,write.1,models.2.2⟩,⟨write.2,fun _ _ h=>h⟩,
      by rw [election_rooted_compose_MEMO_assignment_exact_get,ite_eq_left rfl]⟩

structure ElectionRootedComposeMemoProductReply where
  cache : ElectionRootedComposeMemoState
  value : Option ElectionRationalCycleTable

/-- reversePart is an implementation of the SAME part[:-1]/part[-1]
recursion, not a reordered multiplication. None records an invalid missing
base or dictionary key; all actual calls are proved successful below. -/
def electionRootedComposeMemoProductRun (bound : Nat) (inner : ElectionRationalCycleTable) :
    List Nat → ElectionRootedComposeMemoState → ElectionRootedComposeMemoProductReply
  | reversePart,state =>
    match electionRootedComposeMemoGet reversePart.reverse state.products with
    | some old => ⟨state,some old⟩
    | none => match reversePart with
      | [] => ⟨state,none⟩
      | period::stem =>
        let prepared:=electionRootedComposeMemoEnsurePower bound inner period state
        let child:=electionRootedComposeMemoProductRun bound inner stem prepared
        match child.value with
        | none => child
        | some prefixValue =>
          match electionRootedComposeMemoGet period child.cache.powers with
          | none => ⟨child.cache,none⟩
          | some power =>
            let value:=electionRationalCycleMul bound prefixValue power
            ⟨{child.cache with products:=electionRootedComposeMemoPut (period::stem).reverse value child.cache.products},some value⟩

theorem election_rooted_compose_MEMO_ENTIRE_actual_recursive_PRODUCT_returns_exact_prefix_AND_preserves_BOTH_caches
    (bound : Nat) (inner : ElectionRationalCycleTable) (reversePart : List Nat)
    (state : ElectionRootedComposeMemoState) (models : ElectionRootedComposeMemoStateModels bound inner state) :
    let reply:=electionRootedComposeMemoProductRun bound inner reversePart state
    reply.value=some (electionRationalCyclePrefixProduct bound inner reversePart.reverse) ∧
    ElectionRootedComposeMemoStateModels bound inner reply.cache ∧
    ElectionRootedComposeMemoStateExtends state reply.cache := by
  dsimp only
  induction reversePart generalizing state with
  | nil =>
    rw [electionRootedComposeMemoProductRun,List.reverse_nil,models.1]
    exact ⟨rfl,models,⟨fun _ _ h=>h,fun _ _ h=>h⟩⟩
  | cons period stem ih =>
    cases found:electionRootedComposeMemoGet (period::stem).reverse state.products with
    | some old =>
      rw [electionRootedComposeMemoProductRun,found]
      exact ⟨congrArg some (models.2.2 _ _ found),models,⟨fun _ _ h=>h,fun _ _ h=>h⟩⟩
    | none =>
      let prepared:=electionRootedComposeMemoEnsurePower bound inner period state
      have prepare:=election_rooted_compose_MEMO_actual_POWER_hit_or_write_preserves_models_and_entries bound inner period state models
      let child:=electionRootedComposeMemoProductRun bound inner stem prepared
      have childLaw:=ih prepared prepare.1
      change child.value=_ ∧ ElectionRootedComposeMemoStateModels bound inner child.cache ∧
        ElectionRootedComposeMemoStateExtends prepared child.cache at childLaw
      have power:electionRootedComposeMemoGet period child.cache.powers=some (electionRationalCycleAdams bound inner period):=
        childLaw.2.2.1 _ _ prepare.2.2
      have product:electionRationalCycleMul bound (electionRationalCyclePrefixProduct bound inner stem.reverse)
          (electionRationalCycleAdams bound inner period)=
          electionRationalCyclePrefixProduct bound inner (period::stem).reverse := by
        rw [List.reverse_cons,election_rational_cycle_ENTIRE_source_prefix_product_last]
      have write:=election_rooted_compose_MEMO_assignment_preserves_models_and_ALL_old_entries
        (electionRationalCyclePrefixProduct bound inner) child.cache.products childLaw.2.1.2.2 (period::stem).reverse
      rw [electionRootedComposeMemoProductRun,found]
      let evaluated : ElectionRootedComposeMemoProductReply:=match child.value with
        | none=>child
        | some prefixValue=>match electionRootedComposeMemoGet period child.cache.powers with
          | none=>⟨child.cache,none⟩
          | some stored=>⟨{child.cache with products:=(electionRootedComposeMemoPut (period::stem).reverse
              (electionRationalCycleMul bound prefixValue stored) child.cache.products)},
              some (electionRationalCycleMul bound prefixValue stored)⟩
      change evaluated.value=some (electionRationalCyclePrefixProduct bound inner (period::stem).reverse) ∧
        ElectionRootedComposeMemoStateModels bound inner evaluated.cache ∧
        ElectionRootedComposeMemoStateExtends state evaluated.cache
      dsimp only [evaluated]
      simp only [childLaw.1,power]
      rw [product]
      refine ⟨rfl,⟨write.2 [] _ childLaw.2.1.1,childLaw.2.1.2.1,write.1⟩,?_,?_⟩
      · intro key value old
        exact childLaw.2.2.1 _ _ (prepare.2.1.1 _ _ old)
      · intro key value old
        exact write.2 _ _ (childLaw.2.2.2 _ _ (prepare.2.1.2 _ _ old))

/-- The outer item loop retains zero entries until the final clean,
exactly as the supplied source's get-plus assignments do. -/
def electionRootedComposeMemoItemsRun (bound : Nat) (inner : ElectionRationalCycleTable) :
    ElectionRationalCycleTable → ElectionRootedComposeMemoState → ElectionRationalCycleTable → ElectionRootedComposeMemoProductReply
  | [],state,out => ⟨state,some out⟩
  | entry::rest,state,out =>
    let child:=electionRootedComposeMemoProductRun bound inner entry.1.reverse state
    match child.value with
    | none => child
    | some productValue =>
      let terms:=productValue.map (fun item=>(item.1,entry.2*item.2))
      electionRootedComposeMemoItemsRun bound inner rest child.cache (electionRationalCycleAccumulate terms out)

theorem election_rooted_compose_MEMO_ENTIRE_actual_OUTER_ITEMS_all_accumulation_collisions_AND_retained_caches
    (bound : Nat) (inner outer : ElectionRationalCycleTable) (state : ElectionRootedComposeMemoState)
    (models : ElectionRootedComposeMemoStateModels bound inner state) (initial : ElectionRationalCycleTable) :
    let reply:=electionRootedComposeMemoItemsRun bound inner outer state initial
    reply.value=some (electionRationalCycleAccumulate (electionRationalCycleComposeTerms bound outer inner) initial) ∧
    ElectionRootedComposeMemoStateModels bound inner reply.cache ∧
    ElectionRootedComposeMemoStateExtends state reply.cache := by
  dsimp only
  induction outer generalizing state initial with
  | nil => exact ⟨rfl,models,⟨fun _ _ h=>h,fun _ _ h=>h⟩⟩
  | cons entry rest ih =>
    let child:=electionRootedComposeMemoProductRun bound inner entry.1.reverse state
    have childLaw:=election_rooted_compose_MEMO_ENTIRE_actual_recursive_PRODUCT_returns_exact_prefix_AND_preserves_BOTH_caches
      bound inner entry.1.reverse state models
    simp only [List.reverse_reverse] at childLaw
    change child.value=_ ∧ ElectionRootedComposeMemoStateModels bound inner child.cache ∧
      ElectionRootedComposeMemoStateExtends state child.cache at childLaw
    rw [electionRootedComposeMemoItemsRun]
    change ((match child.value with
      | none=>child
      | some productValue=>electionRootedComposeMemoItemsRun bound inner rest child.cache
        (electionRationalCycleAccumulate (productValue.map (fun (item : List Nat × Rat)=>(item.1,entry.2*item.2))) initial)) : ElectionRootedComposeMemoProductReply).value=_ ∧ _
    rw [childLaw.1]
    have restLaw:=ih child.cache childLaw.2.1
      (electionRationalCycleAccumulate ((electionRationalCyclePrefixProduct bound inner entry.1).map
        (fun item=>(item.1,entry.2*item.2))) initial)
    refine ⟨?_,restLaw.2.1,?_,?_⟩
    · exact restLaw.1.trans (congrArg some (by
        unfold electionRationalCycleComposeTerms electionRationalCycleAccumulate
        rw [List.flatMap_cons,List.foldl_append]))
    · intro key value old;exact restLaw.2.2.1 _ _ (childLaw.2.2.1 _ _ old)
    · intro key value old;exact restLaw.2.2.2 _ _ (childLaw.2.2.2 _ _ old)

def electionRootedComposeMemoRun (bound : Nat) (outer inner : ElectionRationalCycleTable) : ElectionRootedComposeMemoProductReply :=
  let reply:=electionRootedComposeMemoItemsRun bound inner outer electionRootedComposeMemoCold []
  {reply with value:=reply.value.map (electionRationalCycleClean bound)}

/-- This exposes the successful table; success itself is proved for
every actual call, including the empty outer dictionary. -/
def electionRootedComposeMemoValue (bound : Nat) (outer inner : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  (electionRootedComposeMemoRun bound outer inner).value.getD []

theorem election_rooted_compose_MEMO_ENTIRE_literal_LOCAL_DICTIONARIES_and_ITEM_LOOPS_return_exact_WHOLE_composition
    (bound : Nat) (outer inner : ElectionRationalCycleTable) :
    (electionRootedComposeMemoRun bound outer inner).value=some (electionRationalCycleCompose bound outer inner) ∧
    ElectionRootedComposeMemoStateModels bound inner (electionRootedComposeMemoRun bound outer inner).cache ∧
    electionRootedComposeMemoValue bound outer inner=electionRationalCycleCompose bound outer inner := by
  have result:=election_rooted_compose_MEMO_ENTIRE_actual_OUTER_ITEMS_all_accumulation_collisions_AND_retained_caches
    bound inner outer electionRootedComposeMemoCold (election_rooted_compose_MEMO_literal_empty_initialization bound inner) []
  refine ⟨?_,result.2.1,?_⟩
  · change (electionRootedComposeMemoItemsRun bound inner outer electionRootedComposeMemoCold []).value.map
      (electionRationalCycleClean bound)=_
    rw [result.1]
    rfl
  · change ((electionRootedComposeMemoItemsRun bound inner outer electionRootedComposeMemoCold []).value.map
      (electionRationalCycleClean bound)).getD []=_
    rw [result.1]
    rfl

/-- Each compose invocation creates its own powers/products dictionaries;
the C iteration consumes the preceding complete C table in source order. -/
def electionRootedCycleMemoSeseIteration (bound : Nat) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionRationalCycleMul bound electionRationalCycleX
      (electionRootedComposeMemoValue bound (electionRationalCycleFinalPhi bound)
        (electionRootedCycleMemoSeseIteration bound steps))

theorem election_rooted_cycle_MEMO_ENTIRE_all_SOURCE_C_iterations_equal_actual_original_C_states (bound steps : Nat) :
    electionRootedCycleMemoSeseIteration bound steps=electionRationalCycleSeseIteration bound steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionRootedCycleMemoSeseIteration,
      (election_rooted_compose_MEMO_ENTIRE_literal_LOCAL_DICTIONARIES_and_ITEM_LOOPS_return_exact_WHOLE_composition _ _ _).2.2,ih]
    rfl

def electionRootedCycleMemoWholeResult (bound : Nat) : ElectionRationalCycleTable :=
  electionRootedComposeMemoValue bound (electionRationalCycleFinalForest bound)
    (electionRootedCycleMemoSeseIteration bound (bound+1))

theorem election_rooted_cycle_MEMO_ENTIRE_actual_COMPLETE_T_M_C_BODY_with_LOCAL_CACHES_returns_original_WHOLE_result (bound : Nat) :
    electionRootedCycleMemoWholeResult bound=electionRationalCycleAllValidRootedResult bound := by
  unfold electionRootedCycleMemoWholeResult
  rw [(election_rooted_compose_MEMO_ENTIRE_literal_LOCAL_DICTIONARIES_and_ITEM_LOOPS_return_exact_WHOLE_composition _ _ _).2.2,
    election_rooted_cycle_MEMO_ENTIRE_all_SOURCE_C_iterations_equal_actual_original_C_states]
  rfl

/-- SAME shared global dictionary and exact existing read/write effects;
the miss body here executes the newly exposed local memo dictionaries. -/
def electionRootedCycleMemoCacheMiss (state : ElectionRootedCycleCache) (bound : Nat) : ElectionRootedCycleCacheReply :=
  let result:=electionRootedCycleMemoWholeResult bound
  let degreeState:={state with degree:=some (bound:Int)}
  let seriesState:={degreeState with series:=some result}
  ⟨seriesState,result,[.writeDegree (bound:Int),.writeSeries result]⟩

end ReducibleFlow.Formal
