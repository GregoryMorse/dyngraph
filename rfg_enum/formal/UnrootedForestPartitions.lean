module
public import RootedForestAssignments

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A partition with one chosen root in each block, without imposing
an order or a distinguished global vertex. -/
structure RootedPartitionMap (V : Type u) where
  owner : V → V
  idempotent : ∀ v, owner (owner v) = owner v

abbrev AllRootAssignments (V : Type u) :=
  Sigma (fun selected : V → Prop => RootAssignment V selected)

def assignmentPartitionMap (choices : AllRootAssignments V) : RootedPartitionMap V :=
  ⟨choices.snd.owner, fun v => choices.snd.fixed (choices.snd.owner v) (choices.snd.root v)⟩

def partitionMapAssignment (partition : RootedPartitionMap V) : AllRootAssignments V :=
  ⟨fun v => v ≠ partition.owner v,
    ⟨partition.owner, fun v => fun different => different (partition.idempotent v).symm,
      fun _v root => (Classical.byContradiction root).symm⟩⟩

theorem partition_map_assignment_inverse (partition : RootedPartitionMap V) :
    assignmentPartitionMap (partitionMapAssignment partition) = partition := by
  cases partition
  rfl

theorem assignment_partition_map_inverse (choices : AllRootAssignments V) :
    partitionMapAssignment (assignmentPartitionMap choices) = choices := by
  rcases choices with ⟨selected, ⟨owner, roots, fixed⟩⟩
  have selectedEq : (fun v => v ≠ owner v) = selected := by
    funext v
    apply propext
    constructor
    · intro different
      exact Classical.byContradiction (fun root => different (fixed v root).symm)
    · intro chosen same
      exact roots v (same ▸ chosen)
  cases selectedEq
  rfl

def allAssignmentPartitionLabels (V : Type u) :
    LabelIso (AllRootAssignments V) (RootedPartitionMap V) :=
  ⟨assignmentPartitionMap, partitionMapAssignment,
    assignment_partition_map_inverse, partition_map_assignment_inverse⟩

def rootedMapSetoid (partition : RootedPartitionMap V) : Setoid V where
  r := fun a b => partition.owner a = partition.owner b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Exactly one representative per unordered equivalence class.
The map is constant on classes and its chosen vertex stays in the class. -/
abbrev UnrootedPartitionRoots (partition : Setoid V) :=
  {owner : V → V // (∀ v, partition.r (owner v) v) ∧
    (∀ a b, partition.r a b → owner a = owner b)}

abbrev UnrootedRootedChoices (V : Type u) :=
  Sigma (fun partition : Setoid V => UnrootedPartitionRoots partition)

def rootedMapPartitionChoices (partition : RootedPartitionMap V) : UnrootedRootedChoices V :=
  ⟨rootedMapSetoid partition,
    ⟨partition.owner, partition.idempotent, fun _ _ same => same⟩⟩

def partitionChoicesRootedMap (choices : UnrootedRootedChoices V) : RootedPartitionMap V :=
  ⟨choices.snd.val, fun v => choices.snd.property.2 (choices.snd.val v) v (choices.snd.property.1 v)⟩

theorem rooted_map_partition_choices_inverse (partition : RootedPartitionMap V) :
    partitionChoicesRootedMap (rootedMapPartitionChoices partition) = partition := by
  cases partition
  rfl

theorem unrooted_chosen_roots_same_class (partition : Setoid V) (roots : UnrootedPartitionRoots partition)
    (a b : V) : roots.val a = roots.val b ↔ partition.r a b := by
  constructor
  · intro same
    exact partition.trans (partition.symm (roots.property.1 a)) (same.symm ▸ roots.property.1 b)
  · exact roots.property.2 a b

theorem recovered_unrooted_partition (partition : Setoid V) (roots : UnrootedPartitionRoots partition) :
    rootedMapSetoid (partitionChoicesRootedMap ⟨partition, roots⟩) = partition := by
  exact partition_ext (unrooted_chosen_roots_same_class partition roots)

theorem sigma_predicate_same_label {A B : Type u} {P : A → B → Prop}
    {a c : A} {b : B} (first : P a b) (second : P c b) (same : a = c) :
    Sigma.mk (β := fun label => {value // P label value}) a ⟨b, first⟩ =
      Sigma.mk (β := fun label => {value // P label value}) c ⟨b, second⟩ := by
  cases same
  rfl

theorem partition_choices_rooted_map_inverse (choices : UnrootedRootedChoices V) :
    rootedMapPartitionChoices (partitionChoicesRootedMap choices) = choices := by
  rcases choices with ⟨partition, ⟨owner, inside, constant⟩⟩
  have same := recovered_unrooted_partition partition ⟨owner, inside, constant⟩
  change Sigma.mk (β := fun partition : Setoid V => UnrootedPartitionRoots partition)
    (rootedMapSetoid ⟨owner, fun v => constant (owner v) v (inside v)⟩)
    (⟨owner, fun v => constant (owner v) v (inside v), fun _ _ equal => equal⟩ : UnrootedPartitionRoots (rootedMapSetoid
      ⟨owner, fun v => constant (owner v) v (inside v)⟩)) =
      Sigma.mk (β := fun partition : Setoid V => UnrootedPartitionRoots partition)
        partition (⟨owner, inside, constant⟩ : UnrootedPartitionRoots partition)
  exact sigma_predicate_same_label
    (P := fun partition : Setoid V => fun owner : V → V =>
      (∀ v, partition.r (owner v) v) ∧ (∀ a b, partition.r a b → owner a = owner b))
    (b := owner) _ _ same

def unrootedRootedMapLabels (V : Type u) :
    LabelIso (RootedPartitionMap V) (UnrootedRootedChoices V) :=
  ⟨rootedMapPartitionChoices, partitionChoicesRootedMap,
    rooted_map_partition_choices_inverse, partition_choices_rooted_map_inverse⟩

end ReducibleFlow.Formal

