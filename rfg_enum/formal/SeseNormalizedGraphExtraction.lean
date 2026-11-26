module
public import SeseNormalizedCanonicalGeometry

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def seseWithinRelation (E : V → V → Prop) (label : V → Q) (a b : V) : Prop :=
  label a = label b ∧ E a b

theorem sese_within_relation_fibers {E : V → V → Prop} {label : V → Q}
    (fibers : StrongFibers E label) : StrongFibers (seseWithinRelation E label) label := by
  intro a b same
  apply reach_mono (h := fibers a b same)
  intro x y edge
  exact ⟨edge.1, edge.2.1, edge.1.trans edge.2.1.symm, edge.2.2⟩

theorem sese_within_relation_induced (E : V → V → Prop) (label : V → Q) (q : Q) :
    inducedRelation (seseWithinRelation E label) (fun x => label x = q) =
      inducedRelation E (fun x => label x = q) := by
  funext a b
  apply propext
  exact ⟨fun edge => edge.2, fun edge => ⟨a.property.trans b.property.symm, edge⟩⟩

theorem sese_within_substitution_relation (E : V → V → Prop) (label : V → Q)
    (entry exit : Q → V) (outer : Q → Q → Prop) :
    seseSubstitutionRelation (seseWithinRelation E label) label entry exit outer =
      seseSubstitutionRelation E label entry exit outer := by
  funext a b
  apply propext
  constructor
  · rintro (⟨same, _, edge⟩ | crossed)
    · exact Or.inl ⟨same, edge⟩
    · exact Or.inr crossed
  · rintro (⟨same, edge⟩ | crossed)
    · exact Or.inl ⟨same, same, edge⟩
    · exact Or.inr crossed

theorem sese_canonical_atom_returns {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : SesePartitionAtom (everywhereRootSesePartition h vertices complete strong everywhere))
    (different : q ≠ sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) h) :
    ∀ root, T1T2Collapse (attachReturn
      (inducedRelation E (fun x => sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) x = q))
      (seseCanonicalAtomExit h vertices complete strong everywhere q)
      ⟨q.val, sese_partition_entry_label _ q⟩) root := by
  let partition := everywhereRootSesePartition h vertices complete strong everywhere
  let label := sesePartitionLabel partition
  let ports := seseCanonicalAtomPorts h vertices complete strong everywhere
  have notRoot : q.val ≠ h := fun equal => different
    ((sese_partition_entry_label partition q).symm.trans (congrArg label equal))
  have sets := sese_canonical_partition_deleted_block h vertices complete strong everywhere q.val notRoot
  have original := everywhere_return_certificates vertices complete strong everywhere q.val notRoot
  rw [sets, sese_partition_entry_label partition q] at original
  obtain ⟨b, entry, allReturn⟩ := original
  have outside : label h ≠ q := Ne.symm different
  obtain ⟨a, d, ha, hd, edge, _⟩ := first_entry (S := fun x => label x = q)
    (strong h q.val) outside (sese_partition_entry_label partition q)
  have target := (ports.enters a d (fun equal => ha (equal.trans hd)) edge).trans
    (congrArg ports.entry hd)
  have header : b = (⟨q.val, sese_partition_entry_label partition q⟩ : {x // label x = q}) :=
    Subtype.ext ((entry a d ha hd edge).symm.trans target)
  rw [header] at allReturn
  change ∀ root, T1T2Collapse (returnRelation E (fun x => label x = q) ⟨ports.entry q, ports.entryFiber q⟩) root at allReturn
  rw [sese_interface_return_relation ports strong q different] at allReturn
  exact allReturn

noncomputable def extractSeseNormalizedAssembly (vertices : FiniteListing V) (h : V)
    (graph : RootSubsetGraph V (fun _ => True)) : SeseNormalizedAssembly V h := by
  let everywhere := fun root => graph.property.2.2 root True.intro
  let partition := everywhereRootSesePartition h vertices.elements vertices.complete graph.property.1 everywhere
  let label := sesePartitionLabel partition
  let internal := seseWithinRelation graph.val label
  let exits := seseCanonicalAtomExit h vertices.elements vertices.complete graph.property.1 everywhere
  let outer := seseCanonicalAtomOuter h vertices.elements vertices.complete graph.property.1 everywhere
  refine ⟨partition, ⟨(internal, exits, outer), (fun _ _ edge => edge.1),
    (fun x edge => graph.property.2.1 x edge.2),
    sese_within_relation_fibers (sese_canonical_atom_fibers h vertices.elements vertices.complete graph.property.1 everywhere), ?_⟩⟩
  intro q different
  have original := sese_canonical_atom_returns h vertices.elements vertices.complete graph.property.1 everywhere q different
  exact Eq.mpr (congrArg (fun relation => ∀ root, T1T2Collapse
    (attachReturn relation (exits q) ⟨q.val, sese_partition_entry_label partition q⟩) root)
    (sese_within_relation_induced graph.val label q)) original

theorem sese_normalized_compile_extract (vertices : FiniteListing V) (h : V)
    (graph : RootSubsetGraph V (fun _ => True)) :
    compileSeseNormalizedAssembly vertices (extractSeseNormalizedAssembly vertices h graph) = graph := by
  apply Subtype.ext
  change seseSubstitutionRelation
    (seseWithinRelation graph.val (sesePartitionLabel (everywhereRootSesePartition h vertices.elements vertices.complete
      graph.property.1 (fun root => graph.property.2.2 root True.intro))))
    (sesePartitionLabel (everywhereRootSesePartition h vertices.elements vertices.complete
      graph.property.1 (fun root => graph.property.2.2 root True.intro)))
    (seseCanonicalAtomPorts h vertices.elements vertices.complete graph.property.1
      (fun root => graph.property.2.2 root True.intro)).entry
    (seseCanonicalAtomPorts h vertices.elements vertices.complete graph.property.1
      (fun root => graph.property.2.2 root True.intro)).exit
    (seseCanonicalAtomOuter h vertices.elements vertices.complete graph.property.1
      (fun root => graph.property.2.2 root True.intro)).val = graph.val
  rw [sese_within_substitution_relation]
  exact sese_interface_reconstruction (seseCanonicalAtomPorts h vertices.elements vertices.complete graph.property.1
    (fun root => graph.property.2.2 root True.intro))

end ReducibleFlow.Formal

