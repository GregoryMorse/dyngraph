module
public import SeseNormalizedAssemblyData

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_canonical_owner_component {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (x : V) :
    componentOf (deleteVertex E h) ((everywhereRootSesePartition h vertices complete strong everywhere).owner x) =
      componentOf (deleteVertex E h) x :=
  (rootSeseInterface h vertices complete strong everywhere).entryFiber _

noncomputable def seseCanonicalAtomExit {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : SesePartitionAtom (everywhereRootSesePartition h vertices complete strong everywhere)) :
    {x // sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) x = q} := by
  let ports := rootSeseInterface h vertices complete strong everywhere
  refine ⟨ports.exit (componentOf (deleteVertex E h) q.val), Subtype.ext ?_⟩
  exact (congrArg ports.entry (ports.exitFiber _)).trans q.property

noncomputable def seseCanonicalAtomPorts {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    SeseInterface E (sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere)) where
  entry := Subtype.val
  exit := fun q => (seseCanonicalAtomExit h vertices complete strong everywhere q).val
  entryFiber := sese_partition_entry_label _
  exitFiber := fun q => (seseCanonicalAtomExit h vertices complete strong everywhere q).property
  enters := by
    intro a b different edge
    exact everywhere_root_sese_partition_entry h vertices complete strong everywhere
      (fun same => different ((sese_canonical_partition_component_iff h vertices complete strong everywhere a b).mp
        (component_eq_iff.mpr same))) edge
  exits := by
    intro a b different edge
    let ports := rootSeseInterface h vertices complete strong everywhere
    have crossing : componentOf (deleteVertex E h) a ≠ componentOf (deleteVertex E h) b :=
      fun equal => different ((sese_canonical_partition_component_iff h vertices complete strong everywhere a b).mp equal)
    have source := ports.exits a b crossing edge
    exact source.trans (congrArg ports.exit (sese_canonical_owner_component h vertices complete strong everywhere a)).symm

theorem sese_canonical_atom_fibers {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    StrongFibers E (sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere)) := by
  intro a b equal
  have same := (sese_canonical_partition_component_iff h vertices complete strong everywhere a b).mpr equal
  apply reach_mono (h := root_skeleton_fibers E h a b same)
  intro x y edge
  exact ⟨(sese_canonical_partition_component_iff h vertices complete strong everywhere x a).mp edge.1,
    (sese_canonical_partition_component_iff h vertices complete strong everywhere y a).mp edge.2.1, edge.2.2⟩

noncomputable def seseCanonicalAtomOuter {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    ValidFlatGraph (SesePartitionAtom (everywhereRootSesePartition h vertices complete strong everywhere))
      (sesePartitionRoot (everywhereRootSesePartition h vertices complete strong everywhere)) := by
  let partition := everywhereRootSesePartition h vertices complete strong everywhere
  let label := sesePartitionLabel partition
  let outer := quotientRelation E label
  have fibers := sese_canonical_atom_fibers h vertices complete strong everywhere
  refine ⟨outer, ?_, ?_, (fun q edge => edge.1 rfl), ?_⟩
  · intro q r
    have path := quotient_reach_projection (f := label) (strong q.val r.val)
    simpa only [label, sese_partition_entry_label] using path
  · intro C D edge back
    obtain ⟨different, a, b, first, second, ab⟩ := edge.2.2
    have aOut : label a ≠ label h := fun same => edge.1
      (first.symm.trans (same.trans (sese_partition_label_root partition)))
    have bOut : label b ≠ label h := fun same => edge.2.1
      (second.symm.trans (same.trans (sese_partition_label_root partition)))
    have projected : Reach (deleteVertex outer (label h)) (label b) (label a) := by
      have resized : Reach (deleteVertex outer (sesePartitionRoot partition)) (label b) (label a) := by
        simpa only [first, second] using back
      exact Eq.mpr (congrArg (fun root => Reach (deleteVertex outer root) (label b) (label a))
        (sese_partition_label_root partition)) resized
    have lifted := quotient_deleted_reach_lift fibers bOut projected
    have same : SameSCC (deleteVertex E h) a b :=
      ⟨reach_edge ⟨fun equal => aOut (congrArg label equal), fun equal => bOut (congrArg label equal), ab⟩, lifted⟩
    have labels := (sese_canonical_partition_component_iff h vertices complete strong everywhere a b).mp
      (component_eq_iff.mpr same)
    exact different (first.symm.trans (labels.trans second))
  · intro q
    have valid := quotient_reducible vertices complete
      (fun r => ⟨r.val, sese_partition_entry_label partition r⟩) fibers (strong q.val) (everywhere q.val)
    simpa only [sese_partition_entry_label] using valid

end ReducibleFlow.Formal

