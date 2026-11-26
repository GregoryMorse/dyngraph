module
public import PublicationArithmeticReconstruction

/-! Every computation and principal assertion is constrained in the public
record type. The output condition mentions only that independent type, not
the native implementation. Its satisfaction and uniqueness are kernel proofs.
-/
@[expose] public section
namespace ReducibleFlow.Statement

def ArithmeticRecordOutput (candidate : PublicationArithmetic) : Prop :=
  ∀ specified : PublicationArithmetic, specified = candidate

theorem arithmetic_record_output_native : ArithmeticRecordOutput publicationArithmetic :=
  publication_arithmetic_unique

theorem arithmetic_record_output_unique (candidate : PublicationArithmetic)
    (specified : ArithmeticRecordOutput candidate) : candidate = publicationArithmetic :=
  (specified publicationArithmetic).symm

end ReducibleFlow.Statement
