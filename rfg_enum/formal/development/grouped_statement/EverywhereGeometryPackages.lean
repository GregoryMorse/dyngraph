module
public import EverywhereGeometryModels

@[expose] public section
namespace ReducibleFlow.Statement

/-- Exactly the five local every-root clauses of the full geometry proof. -/
theorem everywhere_geometry_package : EverywhereGeometrySpecification :=
  ⟨geometry_package.returns, geometry_package.sese, geometry_package.flat,
    geometry_package.returnDeletion, geometry_package.uniqueReturn⟩

end ReducibleFlow.Statement
