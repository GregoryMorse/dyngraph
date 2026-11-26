module
public import ArithmeticCarrierModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u w

theorem arithmetic_carrier_package : ArithmeticCarrierSpecification.{u,w} := by
  constructor <;> intros <;> rfl

theorem plain_family_setoid_output_native :
    PlainFamilySetoidOutput (@graphFamilyPlainSetoid.{u}) :=
  arithmetic_carrier_package.{u,0}.plain

theorem plain_family_setoid_output_unique (candidate : PlainFamilySetoidValue.{u})
    (specified : PlainFamilySetoidOutput candidate) : @candidate = @graphFamilyPlainSetoid := by
  funext V family
  apply setoid_relation_injective
  exact specified family

end ReducibleFlow.Statement
