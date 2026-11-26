module
public import RefereeArithmeticSolution

@[expose] public section
namespace ReducibleFlow.Statement
def RefereeArithmeticDataOutput (candidate : PublicationArithmeticData6) : Prop :=
  ∀ specified : PublicationArithmeticData6, specified = candidate
theorem referee_arithmetic_data_native : RefereeArithmeticDataOutput arithmeticData :=
  arithmetic_data_unique
theorem referee_arithmetic_data_unique (candidate : PublicationArithmeticData6)
    (specified : RefereeArithmeticDataOutput candidate) : candidate = arithmeticData :=
  (specified arithmeticData).symm
end ReducibleFlow.Statement
