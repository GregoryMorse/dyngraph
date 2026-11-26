module
public import RootedTree
public import FunctionCounting
public import SigmaCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A focus map is a partial parent function; its missing values are UP roots.
Acyclicity is a constraint on the actual function, not an input tree witness. -/
def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

def ForestArc (forest : RootedFocusForest V) (a b : V) : Prop :=
  forest.val a = some b

def ForestBranch (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ d e, d ≠ e ∧ ForestArc forest d v ∧ ForestArc forest e v

def ForestDirectSet (forest : RootedFocusForest V) :=
  {direct : V → Prop // ∀ v, direct v ∨ ForestBranch forest v}

theorem forest_no_self_focus (forest : RootedFocusForest V) (v : V) :
    ¬ ForestArc forest v v := fun edge => forest.property v v edge .refl

theorem forest_has_up (listing : FiniteListing V) (forest : RootedFocusForest V)
    (nonempty : Nonempty V) : ∃ v, forest.val v = none := by
  obtain ⟨x⟩ := nonempty
  obtain ⟨v, _, sink⟩ := finite_acyclic_source
    (S := fun _ => True) listing.elements listing.complete
    (acyclic_reverse forest.property) ⟨x, True.intro⟩
  cases value : forest.val v with
  | none => exact ⟨v, value⟩
  | some w => exact False.elim (sink w True.intro value)

/-- The reachability condition imposes no additional choices on direct sets. -/
theorem forest_direct_reachable (listing : FiniteListing V) (forest : RootedFocusForest V)
    (direct : ForestDirectSet forest) (v : V) :
    ∃ d, direct.val d ∧ Reach (ForestArc forest) d v := by
  have wellFounded := finite_acyclic_wellFounded listing.elements listing.complete forest.property
  induction v using wellFounded.induction with
  | h v ih =>
    by_cases selected : direct.val v
    · exact ⟨v, selected, .refl⟩
    · obtain ⟨d, _, _, edge, _⟩ := (direct.property v).resolve_left selected
      obtain ⟨start, startDirect, path⟩ := ih d edge
      exact ⟨start, startDirect, .tail path edge⟩

noncomputable def branchBitsToDirect (forest : RootedFocusForest V)
    (bits : {v // ForestBranch forest v} → Prop) : ForestDirectSet forest := by
  classical
  exact ⟨fun v => if branch : ForestBranch forest v then bits ⟨v, branch⟩ else True, by
    intro v
    by_cases branch : ForestBranch forest v
    · exact Or.inr branch
    · exact Or.inl (by simp only [dif_neg branch])⟩

def directToBranchBits (forest : RootedFocusForest V) (direct : ForestDirectSet forest) :
    {v // ForestBranch forest v} → Prop := fun v => direct.val v.val

theorem branch_bits_direct_bits (forest : RootedFocusForest V)
    (bits : {v // ForestBranch forest v} → Prop) :
    directToBranchBits forest (branchBitsToDirect forest bits) = bits := by
  classical
  funext v
  change (if branch : ForestBranch forest v.val then bits ⟨v.val, branch⟩ else True) = bits v
  rw [dif_pos v.property]

theorem direct_bits_direct (forest : RootedFocusForest V) (direct : ForestDirectSet forest) :
    branchBitsToDirect forest (directToBranchBits forest direct) = direct := by
  classical
  apply Subtype.ext
  funext v
  change (if branch : ForestBranch forest v then direct.val v else True) = direct.val v
  by_cases branch : ForestBranch forest v
  · rw [dif_pos branch]
  · rw [dif_neg branch]
    exact propext ⟨fun _ => (direct.property v).resolve_right branch, fun _ => True.intro⟩

noncomputable def forestListing (listing : FiniteListing V) : FiniteListing (RootedFocusForest V) :=
  subtypeListing (functionListing listing (optionListing listing) none) _

noncomputable def forestDirectListing (listing : FiniteListing V) (forest : RootedFocusForest V) :
    FiniteListing (ForestDirectSet forest) :=
  subtypeListing (predicateListing listing.elements listing.complete) _

noncomputable def forestBranchListing (listing : FiniteListing V) (forest : RootedFocusForest V) :
    FiniteListing {v // ForestBranch forest v} := subtypeListing listing _

/-- Exact free-bit cardinality for a fixed labeled focus forest. -/
theorem forest_direct_count (listing : FiniteListing V) (forest : RootedFocusForest V) :
    finiteCardinality ⟨forestDirectListing listing forest⟩ =
      2 ^ (forestBranchListing listing forest).elements.length := by
  let branches := forestBranchListing listing forest
  let bitsFinite : Nonempty (FiniteListing ({v // ForestBranch forest v} → Prop)) :=
    ⟨predicateListing branches.elements branches.complete⟩
  rw [cardinality_bijection ⟨forestDirectListing listing forest⟩ bitsFinite
    (directToBranchBits forest) (branchBitsToDirect forest)
    (direct_bits_direct forest) (branch_bits_direct_bits forest)]
  exact cardinality_predicates branches bitsFinite

def ForestDirectPairs (V : Type u) := Sigma (fun forest : RootedFocusForest V => ForestDirectSet forest)

/-- The manuscript's local focus/direct assemblies, including reachability. -/
def FocusAssembly (V : Type u) := {pair : ForestDirectPairs V //
  ∀ v, ∃ d, pair.snd.val d ∧ Reach (ForestArc pair.fst) d v}

noncomputable def focusAssemblyFromPair (listing : FiniteListing V) (pair : ForestDirectPairs V) :
    FocusAssembly V := ⟨pair, forest_direct_reachable listing pair.fst pair.snd⟩

theorem focus_assembly_pair_assembly (listing : FiniteListing V) (assembly : FocusAssembly V) :
    focusAssemblyFromPair listing assembly.val = assembly := by
  apply Subtype.ext
  rfl

noncomputable def forestPairListing (listing : FiniteListing V) : FiniteListing (ForestDirectPairs V) :=
  sigmaListing (forestListing listing) (forestDirectListing listing)

noncomputable def focusAssemblyListing (listing : FiniteListing V) : FiniteListing (FocusAssembly V) :=
  subtypeListing (forestPairListing listing) _

/-- W_top is a sum over all actual acyclic partial focus functions. -/
theorem focus_assembly_weighted_count (listing : FiniteListing V) :
    finiteCardinality ⟨focusAssemblyListing listing⟩ =
      ((forestListing listing).elements.map (fun forest =>
        2 ^ (forestBranchListing listing forest).elements.length)).sum := by
  rw [cardinality_bijection ⟨focusAssemblyListing listing⟩ ⟨forestPairListing listing⟩
    Subtype.val (focusAssemblyFromPair listing)
    (focus_assembly_pair_assembly listing) (fun _ => rfl)]
  have weighted : finiteCardinality ⟨forestPairListing listing⟩ =
      ((forestListing listing).elements.map (fun forest =>
        finiteCardinality ⟨forestDirectListing listing forest⟩)).sum :=
    cardinality_sigma (forestListing listing)
      (fun forest => ⟨forestDirectListing listing forest⟩) ⟨forestPairListing listing⟩
  have sameWeights : (fun forest : RootedFocusForest V =>
      finiteCardinality ⟨forestDirectListing listing forest⟩) =
      (fun forest => 2 ^ (forestBranchListing listing forest).elements.length) :=
    funext (forest_direct_count listing)
  exact weighted.trans (congrArg (fun weight =>
    ((forestListing listing).elements.map weight).sum) sameWeights)

end ReducibleFlow.Formal

