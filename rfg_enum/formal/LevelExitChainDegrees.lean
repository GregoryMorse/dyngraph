module
public import LevelAssemblyDegreeKeys
public import SigmaCounting
public import WeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {I : Type q} {T : I → Type u}

open Classical

theorem selection_size_sigma (layers : FiniteListing I) (targets : ∀ i, FiniteListing (T i))
    (selected : Sigma T → Prop) :
    selectionSize (sigmaListing layers targets).elements selected =
      (layers.elements.map (fun i => selectionSize (targets i).elements
        (fun t => selected ⟨i, t⟩))).sum := by
  have general : ∀ xs : List I,
      selectionSize (listSigma xs (fun i => (targets i).elements)) selected =
        (xs.map (fun i => selectionSize (targets i).elements (fun t => selected ⟨i, t⟩))).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change selectionSize ((targets i).elements.map (fun t => Sigma.mk i t) ++
        listSigma xs (fun j => (targets j).elements)) selected = _
      unfold selectionSize at ih ⊢
      simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
        List.map_cons, List.sum_cons, ih, Function.comp_def]
  exact general layers.elements

/-- Resolved exits target actual nodes in distinct ancestor levels. -/
def levelExitResolvedEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, T i → Prop) :
    F → Sum (Option {v : Sum C F // LevelPhysicalNode ret v}) (Sigma T) → Prop
  | f, .inl v => levelFreePhysicalEdges data escape ret f v
  | f, .inr target => external f target.fst target.snd

noncomputable def levelExitResolvedDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (T i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, T i → Prop) (f : F) : Nat :=
  bipartiteOutDegree
    (sumListing (optionListing (levelPhysicalNodeListing cones frees ret)) (sigmaListing layers targets))
    (levelExitResolvedEdges data escape ret external) f

theorem level_exit_resolved_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (T i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, T i → Prop) (f : F) :
    levelExitResolvedDegree cones frees layers targets data escape ret external f =
      levelFreeBaseDegree cones frees data escape ret f +
        (layers.elements.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by
  unfold levelExitResolvedDegree
  rw [bipartite_out_degree_disjoint_targets]
  change levelFreeBaseDegree cones frees data escape ret f +
    selectionSize (sigmaListing layers targets).elements
      (fun t => external f t.fst t.snd) = _
  rw [selection_size_sigma]
  rfl

theorem level_exit_resolved_degree_with_escape (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (T i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, T i → Prop) (f : F) :
    levelExitResolvedDegree cones frees layers targets data escape ret external f =
      levelNonReturnDegree cones frees data ret f + bitValue (escape f) +
        (layers.elements.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by
  rw [level_exit_resolved_degree, level_free_base_degree]

theorem level_exit_degree_accumulation (beforeLayers afterLayers : List I) (targets : ∀ i, FiniteListing (T i))
    (external : F → ∀ i, T i → Prop) (base : F → Nat) (f : F) :
    base f + ((beforeLayers ++ afterLayers).map
      (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum =
      (base f + (beforeLayers.map
        (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum) +
        (afterLayers.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by
  simp only [List.map_append, List.sum_append, Nat.add_assoc]

theorem level_exit_degree_accumulation_step (beforeLayers : List I) (i : I)
    (targets : ∀ i, FiniteListing (T i)) (external : F → ∀ i, T i → Prop)
    (base : F → Nat) (f : F) :
    base f + ((beforeLayers ++ [i]).map
      (fun j => bipartiteOutDegree (targets j) (fun s t => external s j t) f)).sum =
      (base f + (beforeLayers.map
        (fun j => bipartiteOutDegree (targets j) (fun s t => external s j t) f)).sum) +
        bipartiteOutDegree (targets i) (fun s t => external s i t) f := by
  rw [level_exit_degree_accumulation]
  rfl

/-- Chain indices increase away from the originating level. A minimum
exit is a nonempty settled interface; all earlier interfaces are empty,
and later interfaces remain optional pass-through choices. -/
structure LevelExitChain (F : Type w) (depth : Nat) (targets : Fin depth → Type u) where
  edges : F → ∀ i, targets i → Prop
  minimum : F → Option (Fin depth)
  empty : ∀ f, minimum f = none → ∀ i t, ¬ edges f i t
  settled : ∀ f i, minimum f = some i → ∃ t, edges f i t
  earlier : ∀ f j, minimum f = some j → ∀ i, i.val < j.val → ∀ t, ¬ edges f i t

theorem exit_layer_degree_zero (i : I) (targets : FiniteListing (T i))
    (external : F → ∀ j, T j → Prop) (f : F) :
    bipartiteOutDegree targets (fun s t => external s i t) f = 0 ↔ ∀ t, ¬ external f i t :=
  selection_size_zero_iff_absent targets _

theorem exit_layer_degree_positive (i : I) (targets : FiniteListing (T i))
    (external : F → ∀ j, T j → Prop) (f : F) :
    0 < bipartiteOutDegree targets (fun s t => external s i t) f ↔ ∃ t, external f i t := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have zero := (exit_layer_degree_zero i targets external f).mpr
      (fun t edge => absent ⟨t, edge⟩)
    omega
  · rintro ⟨t, edge⟩
    have nonzero : bipartiteOutDegree targets (fun s t => external s i t) f ≠ 0 := by
      intro zero
      exact (exit_layer_degree_zero i targets external f).mp zero t edge
    omega

theorem exit_chain_minimum_degree {depth : Nat} {targets : Fin depth → Type u}
    (listing : ∀ i, FiniteListing (targets i)) (chain : LevelExitChain F depth targets)
    (f : F) (i : Fin depth) :
    chain.minimum f = some i ↔
      0 < bipartiteOutDegree (listing i) (fun s t => chain.edges s i t) f ∧
        ∀ j, j.val < i.val → bipartiteOutDegree (listing j) (fun s t => chain.edges s j t) f = 0 := by
  constructor
  · intro minimum
    refine ⟨(exit_layer_degree_positive i (listing i) chain.edges f).mpr (chain.settled f i minimum), ?_⟩
    intro j before
    exact (exit_layer_degree_zero j (listing j) chain.edges f).mpr (chain.earlier f i minimum j before)
  · rintro ⟨positive, before⟩
    cases found : chain.minimum f with
    | none =>
      have zero := (exit_layer_degree_zero i (listing i) chain.edges f).mpr (chain.empty f found i)
      omega
    | some j =>
      have atJ := (exit_layer_degree_positive j (listing j) chain.edges f).mpr (chain.settled f j found)
      have notBefore : ¬ j.val < i.val := by
        intro earlier
        have zero := before j earlier
        omega
      have notAfter : ¬ i.val < j.val := by
        intro earlier
        have zero := (exit_layer_degree_zero i (listing i) chain.edges f).mpr
          (chain.earlier f j found i earlier)
        omega
      have same : j = i := Fin.ext (by omega)
      exact congrArg some same

def LevelExitReturnCompatibility {depth : Nat} {targets : Fin depth → Type u}
    (data : LevelAssemblyData C F) (ret : Option F) (chain : LevelExitChain F depth targets) : Prop :=
  ∀ f, chain.minimum f ≠ none ↔ levelReturnShot data ret f = true

theorem level_no_return_shot_no_external_edges {depth : Nat} {targets : Fin depth → Type u}
    (data : LevelAssemblyData C F) (ret : Option F) (chain : LevelExitChain F depth targets)
    (compatible : LevelExitReturnCompatibility data ret chain) (f : F)
    (noShot : levelReturnShot data ret f = false) : ∀ i t, ¬ chain.edges f i t := by
  have minimum : chain.minimum f = none := by
    apply Classical.byContradiction
    intro nonempty
    have shot := (compatible f).mp nonempty
    rw [noShot] at shot
    cases shot
  exact chain.empty f minimum

theorem level_no_return_shot_degree_preserved {depth : Nat} {targets : Fin depth → Type u}
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : FiniteListing (Fin depth))
    (listing : ∀ i, FiniteListing (targets i)) (data : LevelAssemblyData C F) (escape : F → Bool)
    (ret : Option F) (chain : LevelExitChain F depth targets)
    (compatible : LevelExitReturnCompatibility data ret chain) (f : F)
    (noShot : levelReturnShot data ret f = false) :
    levelExitResolvedDegree cones frees layers listing data escape ret chain.edges f =
      levelFreeBaseDegree cones frees data escape ret f := by
  rw [level_exit_resolved_degree]
  have zeros : (layers.elements.map
      (fun i => bipartiteOutDegree (listing i) (fun s t => chain.edges s i t) f)) =
        layers.elements.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i _
    exact (exit_layer_degree_zero i (listing i) chain.edges f).mpr
      (level_no_return_shot_no_external_edges data ret chain compatible f noShot i)
  rw [zeros, sum_map_zero_weights, Nat.add_zero]

end ReducibleFlow.Formal

