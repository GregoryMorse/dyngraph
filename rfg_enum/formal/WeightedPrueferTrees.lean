module
public import PrueferWordSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem append_root_injective {first second : List V} (root : V)
    (same : first ++ [root] = second ++ [root]) : first = second := by
  have reversed := congrArg List.reverse same
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at reversed
  have tails := (List.cons.inj reversed).2
  have restored := congrArg List.reverse tails
  simpa only [List.reverse_reverse] using restored

theorem rooted_pruefer_prefix_exists {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (tree : RootedParentTree V h) :
    ∃ before, (encodeRootedPruefer vertices tree).val = before ++ [h] := by
  have length := (encodeRootedPruefer vertices tree).property.1
  rcases (encodeRootedPruefer vertices tree).property.2 with empty | tailForm
  · rw [empty] at length
    simp only [List.length_nil] at length
    omega
  · exact tailForm

noncomputable def rootedPrueferPrefix {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (tree : RootedParentTree V h) :
    FixedLengthWord V (vertices.elements.length - 2) := by
  let before := Classical.choose (rooted_pruefer_prefix_exists vertices size tree)
  have same := Classical.choose_spec (rooted_pruefer_prefix_exists vertices size tree)
  have length := (encodeRootedPruefer vertices tree).property.1
  rw [same] at length
  simp only [List.length_append, List.length_singleton] at length
  change before.length + 1 = vertices.elements.length - 1 at length
  exact ⟨before, by omega⟩

theorem rooted_pruefer_prefix_append {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (tree : RootedParentTree V h) :
    (encodeRootedPruefer vertices tree).val = (rootedPrueferPrefix vertices size tree).val ++ [h] :=
  Classical.choose_spec (rooted_pruefer_prefix_exists vertices size tree)

def prefixRootedWord {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (word : FixedLengthWord V (vertices.elements.length - 2)) : RootedPrueferWord vertices h :=
  ⟨word.val ++ [h], by rw [List.length_append, List.length_singleton, word.property]; omega,
    Or.inr ⟨word.val, rfl⟩⟩

noncomputable def prefixRootedTree {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (word : FixedLengthWord V (vertices.elements.length - 2)) : RootedParentTree V h :=
  decodeRootedPruefer vertices (prefixRootedWord vertices size word)

theorem tree_prefix_tree {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (tree : RootedParentTree V h) : prefixRootedTree vertices size (rootedPrueferPrefix vertices size tree) = tree := by
  have code : prefixRootedWord vertices size (rootedPrueferPrefix vertices size tree) =
      encodeRootedPruefer vertices tree := Subtype.ext (rooted_pruefer_prefix_append vertices size tree).symm
  rw [prefixRootedTree, code, decode_encode_rooted_pruefer]

theorem prefix_tree_prefix {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (word : FixedLengthWord V (vertices.elements.length - 2)) :
    rootedPrueferPrefix vertices size (prefixRootedTree (h := h) vertices size word) = word := by
  apply Subtype.ext
  apply append_root_injective h
  have encoded := encode_decode_rooted_pruefer vertices (prefixRootedWord (h := h) vertices size word)
  have value := congrArg Subtype.val encoded
  exact (rooted_pruefer_prefix_append vertices size (prefixRootedTree vertices size word)).symm.trans value

noncomputable def rootedPrefixLabels {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length) :
    LabelIso (RootedParentTree V h) (FixedLengthWord V (vertices.elements.length - 2)) :=
  ⟨rootedPrueferPrefix vertices size, prefixRootedTree vertices size,
    tree_prefix_tree vertices size, prefix_tree_prefix vertices size⟩

theorem tree_pruefer_prefix_weight {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (capacity : V → Nat) (tree : RootedParentTree V h) :
    treeParentWeight vertices capacity tree =
      capacity h * (((rootedPrueferPrefix vertices size tree).val.map capacity).prod) := by
  rw [rooted_parent_word_weight vertices.elements.length vertices tree rfl capacity]
  change (((encodeRootedPruefer vertices tree).val).map capacity).prod = _
  rw [rooted_pruefer_prefix_append vertices size tree, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_comm]

def TreeSourcesAllowed {h : V} (allowed : V → Prop) (tree : RootedParentTree V h) : Prop :=
  ∀ a b, TreeArc tree a b → allowed a

theorem tree_sources_allowed_word_iff {h : V} (vertices : FiniteListing V) (allowed : V → Prop)
    (tree : RootedParentTree V h) :
    TreeSourcesAllowed allowed tree ↔ ∀ v, v ∈ (encodeRootedPruefer vertices tree).val → allowed v := by
  constructor
  · intro sources v member
    obtain ⟨w, edge⟩ := (rooted_parent_word_occurs _ vertices tree rfl v).mp member
    exact sources v w edge
  · intro letters a b edge
    exact letters a ((rooted_parent_word_occurs _ vertices tree rfl a).mpr ⟨b, edge⟩)

theorem tree_sources_allowed_prefix_iff {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (allowed : V → Prop) (rootAllowed : allowed h)
    (tree : RootedParentTree V h) :
    TreeSourcesAllowed allowed tree ↔
      ∀ v, v ∈ (rootedPrueferPrefix vertices size tree).val → allowed v := by
  rw [tree_sources_allowed_word_iff, rooted_pruefer_prefix_append vertices size tree]
  constructor
  · intro full v member
    exact full v (List.mem_append_left [h] member)
  · intro before v member
    rcases List.mem_append.mp member with beforeMember | rootMember
    · exact before v beforeMember
    · exact (List.mem_singleton.mp rootMember) ▸ rootAllowed

abbrev AllowedParentTree (V : Type u) (h : V) (allowed : V → Prop) :=
  {tree : RootedParentTree V h // TreeSourcesAllowed allowed tree}

noncomputable def allowedParentTreeListing (vertices : FiniteListing V) (h : V) (allowed : V → Prop) :
    FiniteListing (AllowedParentTree V h allowed) := subtypeListing (rootedParentTreeListing vertices h) _

noncomputable def encodeAllowedPruefer {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (allowed : V → Prop) (rootAllowed : allowed h) (tree : AllowedParentTree V h allowed) :
    FixedLengthWord {v // allowed v} (vertices.elements.length - 2) := by
  let before := rootedPrueferPrefix vertices size tree.val
  have letters := (tree_sources_allowed_prefix_iff vertices size allowed rootAllowed tree.val).mp tree.property
  let word := allowedWord allowed before.val letters
  have values : word.map Subtype.val = before.val := allowed_word_values allowed before.val letters
  have length := congrArg List.length values
  simp only [List.length_map] at length
  exact ⟨word, length.trans before.property⟩

theorem encode_allowed_pruefer_values {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (allowed : V → Prop) (rootAllowed : allowed h) (tree : AllowedParentTree V h allowed) :
    (encodeAllowedPruefer vertices size allowed rootAllowed tree).val.map Subtype.val =
      (rootedPrueferPrefix vertices size tree.val).val := by
  exact allowed_word_values allowed _
    ((tree_sources_allowed_prefix_iff vertices size allowed rootAllowed tree.val).mp tree.property)

def unrestrictedAllowedPrefix (vertices : FiniteListing V) (allowed : V → Prop)
    (word : FixedLengthWord {v // allowed v} (vertices.elements.length - 2)) :
    FixedLengthWord V (vertices.elements.length - 2) :=
  ⟨word.val.map Subtype.val, by rw [List.length_map, word.property]⟩

noncomputable def decodeAllowedPruefer {h : V} (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (allowed : V → Prop) (rootAllowed : allowed h)
    (word : FixedLengthWord {v // allowed v} (vertices.elements.length - 2)) : AllowedParentTree V h allowed := by
  let before := unrestrictedAllowedPrefix vertices allowed word
  let tree := prefixRootedTree (h := h) vertices size before
  have prefixSame := prefix_tree_prefix (h := h) vertices size before
  refine ⟨tree, (tree_sources_allowed_prefix_iff vertices size allowed rootAllowed tree).mpr ?_⟩
  intro v member
  rw [prefixSame] at member
  obtain ⟨old, _, same⟩ := List.mem_map.mp member
  exact same ▸ old.property

theorem decode_encode_allowed_pruefer {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (allowed : V → Prop) (rootAllowed : allowed h)
    (tree : AllowedParentTree V h allowed) :
    decodeAllowedPruefer vertices size allowed rootAllowed
      (encodeAllowedPruefer vertices size allowed rootAllowed tree) = tree := by
  have prefixSame : unrestrictedAllowedPrefix vertices allowed
      (encodeAllowedPruefer vertices size allowed rootAllowed tree) = rootedPrueferPrefix vertices size tree.val :=
    Subtype.ext (encode_allowed_pruefer_values vertices size allowed rootAllowed tree)
  apply Subtype.ext
  change prefixRootedTree vertices size (unrestrictedAllowedPrefix vertices allowed
      (encodeAllowedPruefer vertices size allowed rootAllowed tree)) = tree.val
  rw [prefixSame, tree_prefix_tree]

theorem encode_decode_allowed_pruefer {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (allowed : V → Prop) (rootAllowed : allowed h)
    (word : FixedLengthWord {v // allowed v} (vertices.elements.length - 2)) :
    encodeAllowedPruefer vertices size allowed rootAllowed
      (decodeAllowedPruefer vertices size allowed rootAllowed word) = word := by
  apply Subtype.ext
  apply subtype_value_list_injective
  rw [encode_allowed_pruefer_values]
  change (rootedPrueferPrefix vertices size (prefixRootedTree (h := h) vertices size
    (unrestrictedAllowedPrefix vertices allowed word))).val = _
  exact congrArg Subtype.val (prefix_tree_prefix (h := h) vertices size
    (unrestrictedAllowedPrefix vertices allowed word))

noncomputable def allowedPrueferLabels {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (allowed : V → Prop) (rootAllowed : allowed h) :
    LabelIso (AllowedParentTree V h allowed) (FixedLengthWord {v // allowed v} (vertices.elements.length - 2)) :=
  ⟨encodeAllowedPruefer vertices size allowed rootAllowed, decodeAllowedPruefer vertices size allowed rootAllowed,
    decode_encode_allowed_pruefer vertices size allowed rootAllowed,
    encode_decode_allowed_pruefer vertices size allowed rootAllowed⟩

/-- Weighted Pruefer evaluation with forbidden parent labels, on actual
rooted parent trees. The retained alphabet may be a strict subset of the
vertices, but must contain the distinguished root. -/
theorem weighted_pruefer_forbidden_parents {h : V} (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (capacity : V → Nat)
    (allowed : V → Prop) (rootAllowed : allowed h) :
    ((allowedParentTreeListing vertices h allowed).elements.map
      (fun tree => treeParentWeight vertices capacity tree.val)).sum =
      capacity h * (((subtypeListing vertices allowed).elements.map (fun v => capacity v.val)).sum ^
        (vertices.elements.length - 2)) := by
  let alphabet := subtypeListing vertices allowed
  have transported := weighted_sum_relabel (allowedParentTreeListing vertices h allowed)
    (fixedLengthWordListing alphabet (vertices.elements.length - 2))
    (allowedPrueferLabels vertices size allowed rootAllowed)
    (fun tree => treeParentWeight vertices capacity tree.val)
    (fun word => capacity h * (word.val.map (fun v => capacity v.val)).prod) (by
      intro tree
      rw [tree_pruefer_prefix_weight vertices size capacity tree.val]
      have values := congrArg (fun word : List V => (word.map capacity).prod)
        (encode_allowed_pruefer_values vertices size allowed rootAllowed tree)
      simp only [List.map_map, Function.comp_def] at values
      exact congrArg (fun product => capacity h * product) values.symm)
  rw [transported, sum_map_mul_left_nat, fixed_length_word_capacity_sum]

end ReducibleFlow.Formal

