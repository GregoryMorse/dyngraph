module
public import ProtectedPartitionReindexing
public import PartitionRetainedRoots

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev ProtectedRootRetainedChoices (partition : Setoid V) (a b : V) :=
  Sigma (fun roots : ProtectedPartitionRoots partition a b =>
    RootRetainedSet V (fun v => v ≠ roots.val.val v))

abbrev ProtectedRetainedPartitionRoots (partition : Setoid V) (allowed : V → Prop) (a b : V) :=
  {roots : ProtectedPartitionRoots partition a b // ∀ v, allowed (roots.val.val v)}

abbrev ProtectedRetainedRootChoices (partition : Setoid V) (a b : V) :=
  Sigma (fun allowed : V → Prop => ProtectedRetainedPartitionRoots partition allowed a b)

def swapProtectedPartitionRetained (partition : Setoid V) (a b : V)
    (choices : ProtectedRootRetainedChoices partition a b) :
    ProtectedRetainedRootChoices partition a b :=
  ⟨choices.snd.val, ⟨choices.fst, fun v => choices.snd.property (choices.fst.val.val v)
    (fun different => different
      (choices.fst.val.property.2 (choices.fst.val.val v) v (choices.fst.val.property.1 v)).symm)⟩⟩

def swapProtectedRetainedPartition (partition : Setoid V) (a b : V)
    (choices : ProtectedRetainedRootChoices partition a b) :
    ProtectedRootRetainedChoices partition a b :=
  ⟨choices.snd.val, ⟨choices.fst, fun v fixed =>
    (Classical.byContradiction fixed : v = choices.snd.val.val.val v).symm ▸ choices.snd.property v⟩⟩

theorem protected_partition_retained_swap_inverse (partition : Setoid V) (a b : V)
    (choices : ProtectedRootRetainedChoices partition a b) :
    swapProtectedRetainedPartition partition a b (swapProtectedPartitionRetained partition a b choices) = choices := by
  rcases choices with ⟨roots, ⟨allowed, retained⟩⟩
  rfl

theorem protected_retained_partition_swap_inverse (partition : Setoid V) (a b : V)
    (choices : ProtectedRetainedRootChoices partition a b) :
    swapProtectedPartitionRetained partition a b (swapProtectedRetainedPartition partition a b choices) = choices := by
  rcases choices with ⟨allowed, ⟨roots, retained⟩⟩
  rfl

def protectedPartitionRetainedSwapLabels (partition : Setoid V) (a b : V) :
    LabelIso (ProtectedRootRetainedChoices partition a b) (ProtectedRetainedRootChoices partition a b) :=
  ⟨swapProtectedPartitionRetained partition a b, swapProtectedRetainedPartition partition a b,
    protected_partition_retained_swap_inverse partition a b, protected_retained_partition_swap_inverse partition a b⟩

noncomputable def protectedRootRetainedListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (a b : V) : FiniteListing (ProtectedRootRetainedChoices partition a b) :=
  sigmaListing (protectedPartitionRootsListing vertices base partition a b)
    (fun roots => rootRetainedSetListing vertices (fun v => v ≠ roots.val.val v))

noncomputable def protectedRetainedPartitionRootsListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (allowed : V → Prop) (a b : V) :
    FiniteListing (ProtectedRetainedPartitionRoots partition allowed a b) :=
  subtypeListing (protectedPartitionRootsListing vertices base partition a b) _

noncomputable def protectedRetainedRootChoicesListing (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (a b : V) : FiniteListing (ProtectedRetainedRootChoices partition a b) :=
  sigmaListing (predicateListing vertices.elements vertices.complete)
    (fun allowed => protectedRetainedPartitionRootsListing vertices base partition allowed a b)

theorem protected_partition_retained_sum_swap (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (a b : V) (weight : ProtectedRootRetainedChoices partition a b → Int) :
    ((protectedPartitionRootsListing vertices base partition a b).elements.map (fun roots =>
      ((rootRetainedSetListing vertices (fun v => v ≠ roots.val.val v)).elements.map
        (fun allowed => weight ⟨roots, allowed⟩)).sum)).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
        ((protectedRetainedPartitionRootsListing vertices base partition allowed a b).elements.map
          (fun roots => weight (swapProtectedRetainedPartition partition a b ⟨allowed, roots⟩))).sum)).sum := by
  have first := weighted_sigma_sum_integer (protectedPartitionRootsListing vertices base partition a b)
    (fun roots => rootRetainedSetListing vertices (fun v => v ≠ roots.val.val v)) weight
  have second := weighted_sigma_sum_integer (predicateListing vertices.elements vertices.complete)
    (fun allowed => protectedRetainedPartitionRootsListing vertices base partition allowed a b)
    (fun choices => weight (swapProtectedRetainedPartition partition a b choices))
  have transported := weighted_sum_relabel_integer (protectedRootRetainedListing vertices base partition a b)
    (protectedRetainedRootChoicesListing vertices base partition a b) (protectedPartitionRetainedSwapLabels partition a b)
    weight (fun choices => weight (swapProtectedRetainedPartition partition a b choices))
    (fun choices => congrArg weight (protected_partition_retained_swap_inverse partition a b choices).symm)
  exact first.symm.trans (transported.trans second)

abbrev AllowedProtectedPartitionRoot (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (block : Quotient partition) :=
  {v : PartitionBlock partition block // allowed v.val ∧
    (block = Quotient.mk partition a → v.val = a) ∧
    (block = Quotient.mk partition b → v.val = b)}

abbrev AllowedProtectedPartitionRootSystem (partition : Setoid V) (allowed : V → Prop) (a b : V) :=
  ∀ block : Quotient partition, AllowedProtectedPartitionRoot partition allowed a b block

def protectedRetainedRootsToSystem (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (roots : ProtectedRetainedPartitionRoots partition allowed a b) :
    AllowedProtectedPartitionRootSystem partition allowed a b :=
  fun block => ⟨rootsToBlockSystem partition roots.val.val block, by
    refine ⟨?_, ?_, ?_⟩
    · induction block using Quotient.inductionOn with
      | h v => exact roots.property v
    · intro same
      subst block
      exact roots.val.property.1
    · intro same
      subst block
      exact roots.val.property.2⟩

def protectedRetainedSystemToRoots (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (system : AllowedProtectedPartitionRootSystem partition allowed a b) :
    ProtectedRetainedPartitionRoots partition allowed a b :=
  ⟨⟨blockSystemToRoots partition (fun block => (system block).val),
      (system (Quotient.mk partition a)).property.2.1 rfl,
      (system (Quotient.mk partition b)).property.2.2 rfl⟩,
    fun v => (system (Quotient.mk partition v)).property.1⟩

theorem protected_retained_system_roots_inverse (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (roots : ProtectedRetainedPartitionRoots partition allowed a b) :
    protectedRetainedSystemToRoots partition allowed a b
      (protectedRetainedRootsToSystem partition allowed a b roots) = roots :=
  Subtype.ext (Subtype.ext (block_system_roots_inverse partition roots.val.val))

theorem protected_retained_roots_system_inverse (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (system : AllowedProtectedPartitionRootSystem partition allowed a b) :
    protectedRetainedRootsToSystem partition allowed a b
      (protectedRetainedSystemToRoots partition allowed a b system) = system := by
  funext block
  apply Subtype.ext
  exact congrFun (roots_block_system_inverse partition (fun block => (system block).val)) block

def protectedRetainedPartitionSystemLabels (partition : Setoid V) (allowed : V → Prop) (a b : V) :
    LabelIso (ProtectedRetainedPartitionRoots partition allowed a b)
      (AllowedProtectedPartitionRootSystem partition allowed a b) :=
  ⟨protectedRetainedRootsToSystem partition allowed a b, protectedRetainedSystemToRoots partition allowed a b,
    protected_retained_system_roots_inverse partition allowed a b, protected_retained_roots_system_inverse partition allowed a b⟩

noncomputable def allowedProtectedPartitionRootListing (vertices : FiniteListing V)
    (partition : Setoid V) (allowed : V → Prop) (a b : V) (block : Quotient partition) :
    FiniteListing (AllowedProtectedPartitionRoot partition allowed a b block) :=
  subtypeListing (partitionBlockListing vertices partition block) _

noncomputable def allowedProtectedPartitionRootSystemListing (vertices : FiniteListing V)
    (partition : Setoid V) (allowed : V → Prop) (a b : V) :
    FiniteListing (AllowedProtectedPartitionRootSystem partition allowed a b) :=
  generalPiListing (quotientListing vertices partition)
    (allowedProtectedPartitionRootListing vertices partition allowed a b)

/-- Protected roots are fixed, while ordinary block roots remain independent
choices in the retained part of each block. Incompatible blocks give zero. -/
theorem protected_retained_root_sum_independent (vertices : FiniteListing V) (base : V)
    (partition : Setoid V) (allowed : V → Prop) (a b : V)
    (weight : ∀ block, PartitionBlock partition block → Nat) :
    ((protectedRetainedPartitionRootsListing vertices base partition allowed a b).elements.map (fun roots =>
      ((quotientListing vertices partition).elements.map (fun block =>
        weight block (rootsToBlockSystem partition roots.val.val block))).prod)).sum =
      ((quotientListing vertices partition).elements.map (fun block =>
        ((allowedProtectedPartitionRootListing vertices partition allowed a b block).elements.map
          (fun v => weight block v.val)).sum)).prod := by
  have transported := weighted_sum_relabel
    (protectedRetainedPartitionRootsListing vertices base partition allowed a b)
    (allowedProtectedPartitionRootSystemListing vertices partition allowed a b)
    (protectedRetainedPartitionSystemLabels partition allowed a b)
    (fun roots => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (rootsToBlockSystem partition roots.val.val block))).prod)
    (fun system => ((quotientListing vertices partition).elements.map (fun block =>
      weight block (system block).val)).prod) (fun _ => rfl)
  exact transported.trans (weighted_pi_sum_general (quotientListing vertices partition)
    (allowedProtectedPartitionRootListing vertices partition allowed a b)
    (fun block v => weight block v.val))

end ReducibleFlow.Formal

