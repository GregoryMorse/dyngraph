module
public import UnifiedDeterminantModels

@[expose] public section
namespace ReducibleFlow.Statement

theorem unified_gamma_determinant_specification_iff :
    UnifiedGammaDeterminantSpecification ↔ StandardGammaDeterminantSpecification := by
  constructor
  · intro h
    exact ⟨fun n nodes parents unique periods payloads =>
        (h n nodes parents unique periods payloads).1,
      fun n nodes parents unique periods payloads =>
        (h n nodes parents unique periods payloads).2.1,
      fun n nodes parents unique periods payloads =>
        (h n nodes parents unique periods payloads).2.2⟩
  · intro h n nodes parents unique periods payloads
    exact ⟨h.trees n nodes parents unique periods payloads,
      h.nonnegative n nodes parents unique periods payloads,
      h.forbidden n nodes parents unique periods payloads⟩

theorem unified_gamma_determinant_package : UnifiedGammaDeterminantSpecification :=
  unified_gamma_determinant_specification_iff.mpr standard_gamma_determinant_package

#print axioms unified_gamma_determinant_specification_iff
#print axioms unified_gamma_determinant_package

end ReducibleFlow.Statement
