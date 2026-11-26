module
public import WordHashCommonROMNativeCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMNativeAllowanceValue

def value : Nat := 5172722

theorem value_eq : value=WordHashCommonROMNativeCall.allowance := by
  decide +kernel

theorem linear_pair_eq (offset : Nat) :
    offset+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance=
      offset+value+value := by
  have first:=congrArg (fun amount : Nat => offset+amount+WordHashCommonROMNativeCall.allowance) value_eq.symm
  have second:=congrArg (fun amount : Nat => offset+value+amount) value_eq.symm
  exact first.trans second

end DynamicLexBFS.WordHashCommonROMNativeAllowanceValue
