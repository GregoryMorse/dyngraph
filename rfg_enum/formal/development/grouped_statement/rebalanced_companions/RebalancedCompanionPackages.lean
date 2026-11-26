module
public import RootedEnumerationSolutionRoot
public import StructuralDataPackages
public import SelfcoreFamilyPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

structure RootedNormalFormSpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E)

theorem rooted_normal_form_package : RootedNormalFormSpecification := by
  constructor
  intro n E loopless connected
  exact unpointed_contraction_theorem (finListing n) E loopless connected

#print axioms rooted_normal_form_package
end ReducibleFlow.Statement
