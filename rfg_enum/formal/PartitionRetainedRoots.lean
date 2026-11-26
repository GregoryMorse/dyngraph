module
public import PartitionClosedFactors

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev RootRetainedPartitionChoices (partition : Setoid V) :=
  Sigma (fun roots : UnrootedPartitionRoots partition =>
    RootRetainedSet V (fun v => v ≠ roots.val v))

abbrev RetainedPartitionRoots (partition : Setoid V) (allowed : V → Prop) :=
  {roots : UnrootedPartitionRoots partition // ∀ v, allowed (roots.val v)}

abbrev RetainedPartitionRootChoices (partition : Setoid V) :=
  Sigma (fun allowed : V → Prop => RetainedPartitionRoots partition allowed)

def swapPartitionRetained (partition : Setoid V) (choices : RootRetainedPartitionChoices partition) :
    RetainedPartitionRootChoices partition :=
  ⟨choices.snd.val, ⟨choices.fst, fun v => choices.snd.property (choices.fst.val v)
    (fun different => different
      (choices.fst.property.2 (choices.fst.val v) v (choices.fst.property.1 v)).symm)⟩⟩

def swapRetainedPartition (partition : Setoid V) (choices : RetainedPartitionRootChoices partition) :
    RootRetainedPartitionChoices partition :=
  ⟨choices.snd.val, ⟨choices.fst, fun v fixed =>
    (Classical.byContradiction fixed : v = choices.snd.val.val v).symm ▸ choices.snd.property v⟩⟩

theorem partition_retained_swap_inverse (partition : Setoid V)
    (choices : RootRetainedPartitionChoices partition) :
    swapRetainedPartition partition (swapPartitionRetained partition choices) = choices := by
  rcases choices with ⟨roots, ⟨allowed, retained⟩⟩
  rfl

theorem retained_partition_swap_inverse (partition : Setoid V)
    (choices : RetainedPartitionRootChoices partition) :
    swapPartitionRetained partition (swapRetainedPartition partition choices) = choices := by
  rcases choices with ⟨allowed, ⟨roots, retained⟩⟩
  rfl

def partitionRetainedSwapLabels (partition : Setoid V) :
    LabelIso (RootRetainedPartitionChoices partition) (RetainedPartitionRootChoices partition) :=
  ⟨swapPartitionRetained partition, swapRetainedPartition partition,
    partition_retained_swap_inverse partition, retained_partition_swap_inverse partition⟩

noncomputable def rootRetainedPartitionListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) : FiniteListing (RootRetainedPartitionChoices partition) :=
  sigmaListing (unrootedPartitionRootsListing vertices base partition)
    (fun roots => rootRetainedSetListing vertices (fun v => v ≠ roots.val v))

noncomputable def retainedPartitionRootsListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (allowed : V → Prop) : FiniteListing (RetainedPartitionRoots partition allowed) :=
  subtypeListing (unrootedPartitionRootsListing vertices base partition) _

noncomputable def retainedPartitionRootChoicesListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) : FiniteListing (RetainedPartitionRootChoices partition) :=
  sigmaListing (predicateListing vertices.elements vertices.complete)
    (retainedPartitionRootsListing vertices base partition)

theorem partition_retained_sum_swap (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (weight : RootRetainedPartitionChoices partition → Int) :
    ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
      ((rootRetainedSetListing vertices (fun v => v ≠ roots.val v)).elements.map
        (fun allowed => weight ⟨roots, allowed⟩)).sum)).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
        ((retainedPartitionRootsListing vertices base partition allowed).elements.map
          (fun roots => weight (swapRetainedPartition partition ⟨allowed, roots⟩))).sum)).sum := by
  have first := weighted_sigma_sum_integer (unrootedPartitionRootsListing vertices base partition)
    (fun roots => rootRetainedSetListing vertices (fun v => v ≠ roots.val v)) weight
  have second := weighted_sigma_sum_integer (predicateListing vertices.elements vertices.complete)
    (retainedPartitionRootsListing vertices base partition)
    (fun choices => weight (swapRetainedPartition partition choices))
  have transported := weighted_sum_relabel_integer (rootRetainedPartitionListing vertices base partition)
    (retainedPartitionRootChoicesListing vertices base partition) (partitionRetainedSwapLabels partition)
    weight (fun choices => weight (swapRetainedPartition partition choices))
    (fun choices => congrArg weight (partition_retained_swap_inverse partition choices).symm)
  exact first.symm.trans (transported.trans second)

abbrev AllowedPartitionRootSystem (partition : Setoid V) (allowed : V → Prop) :=
  ∀ block : Quotient partition, {v : PartitionBlock partition block // allowed v.val}

def retainedRootsToSystem (partition : Setoid V) (allowed : V → Prop)
    (roots : RetainedPartitionRoots partition allowed) : AllowedPartitionRootSystem partition allowed :=
  fun block => ⟨rootsToBlockSystem partition roots.val block, by
    induction block using Quotient.inductionOn with
    | h v => exact roots.property v⟩

def retainedSystemToRoots (partition : Setoid V) (allowed : V → Prop)
    (system : AllowedPartitionRootSystem partition allowed) : RetainedPartitionRoots partition allowed :=
  ⟨blockSystemToRoots partition (fun block => (system block).val),
    fun v => (system (Quotient.mk partition v)).property⟩

theorem retained_system_roots_inverse (partition : Setoid V) (allowed : V → Prop)
    (roots : RetainedPartitionRoots partition allowed) :
    retainedSystemToRoots partition allowed (retainedRootsToSystem partition allowed roots) = roots :=
  Subtype.ext (block_system_roots_inverse partition roots.val)

theorem retained_roots_system_inverse (partition : Setoid V) (allowed : V → Prop)
    (system : AllowedPartitionRootSystem partition allowed) :
    retainedRootsToSystem partition allowed (retainedSystemToRoots partition allowed system) = system := by
  funext block
  apply Subtype.ext
  exact congrFun (roots_block_system_inverse partition (fun block => (system block).val)) block

def retainedPartitionSystemLabels (partition : Setoid V) (allowed : V → Prop) :
    LabelIso (RetainedPartitionRoots partition allowed) (AllowedPartitionRootSystem partition allowed) :=
  ⟨retainedRootsToSystem partition allowed, retainedSystemToRoots partition allowed,
    retained_system_roots_inverse partition allowed, retained_roots_system_inverse partition allowed⟩

noncomputable def allowedPartitionRootSystemListing (vertices : FiniteListing V)
    (partition : Setoid V) (allowed : V → Prop) :
    FiniteListing (AllowedPartitionRootSystem partition allowed) :=
  generalPiListing (quotientListing vertices partition)
    (fun block => subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val))

/-- Even with the retained-set constraint, roots are independent
choices inside the retained part of each block. Empty parts give zero. -/
theorem retained_root_sum_independent (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (allowed : V → Prop)
    (weight : ∀ block, PartitionBlock partition block → Nat) :
    ((retainedPartitionRootsListing vertices base partition allowed).elements.map (fun roots =>
      ((quotientListing vertices partition).elements.map (fun block =>
        weight block (rootsToBlockSystem partition roots.val block))).prod)).sum =
      ((quotientListing vertices partition).elements.map (fun block =>
        ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
          (fun v => weight block v.val)).sum)).prod := by
  have transported := weighted_sum_relabel (retainedPartitionRootsListing vertices base partition allowed)
    (allowedPartitionRootSystemListing vertices partition allowed) (retainedPartitionSystemLabels partition allowed)
    (fun roots => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (rootsToBlockSystem partition roots.val block))).prod)
    (fun system => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (system block).val)).prod) (fun _ => rfl)
  exact transported.trans (weighted_pi_sum_general (quotientListing vertices partition)
    (fun block => subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val))
    (fun block v => weight block v.val))

end ReducibleFlow.Formal

