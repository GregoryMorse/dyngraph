module
public import ExecutableHeaderMass
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace ReducibleFlow.Formal

theorem executable_two_unit_mass : compactHeaderMass [1, 1] = 1 := by
  cbv

theorem executable_three_unit_mass : compactHeaderMass [1, 1, 1] = 17 := by
  cbv

theorem executable_four_unit_mass : compactHeaderMass [1, 1, 1, 1] = 1162 := by
  cbv

theorem executable_five_unit_mass : compactHeaderMass [1, 1, 1, 1, 1] = 218969 := by
  cbv

theorem actual_two_unit_count : SomewhereStrongNumber 2 = 1 :=
  (executable_unit_header_count 2).symm.trans executable_two_unit_mass

theorem actual_three_unit_count : SomewhereStrongNumber 3 = 17 :=
  (executable_unit_header_count 3).symm.trans executable_three_unit_mass

theorem actual_four_unit_count : SomewhereStrongNumber 4 = 1162 :=
  (executable_unit_header_count 4).symm.trans executable_four_unit_mass

theorem actual_five_unit_count : SomewhereStrongNumber 5 = 218969 :=
  (executable_unit_header_count 5).symm.trans executable_five_unit_mass

end ReducibleFlow.Formal

