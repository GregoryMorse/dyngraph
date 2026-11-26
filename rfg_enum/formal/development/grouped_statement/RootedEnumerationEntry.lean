module
public import RootedPublicationPackages
public import RootedInventoryPackages
public import RootedLabeledPackages

/-! Rooted enumeration is one subject; structural geometry and decorated
orbit transfer remain explicit in the structural subject of the linked
layout. The combined paper/proof scope is unchanged. -/
@[expose] public section
namespace ReducibleFlow.Statement

/-- Loop/entry transformations, the complete costed labeled evaluator and
all entry-preserving and distinct-endpoint Burnside counts. -/
structure RootedEnumerationSpecification : Prop where
  identities : IdentitySpecification
  labeled : RootedLabeledSpecification ∧
    ∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F
  equivariant : RootedInventorySpecification

theorem rooted_enumeration_package : RootedEnumerationSpecification := by
  exact ⟨rooted_publication_package.identities, rooted_labeled_endpoints,
    rooted_inventory_package⟩

end ReducibleFlow.Statement
