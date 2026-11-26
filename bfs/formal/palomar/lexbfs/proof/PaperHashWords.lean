module
public import Std

@[expose] public section

/-! Finite keys and modulo-word arithmetic in the paper's word-RAM model.
This introduces no packet, interpreter, compiler or ABI representation. -/
namespace DynamicLexBFS.PaperHashWords

abbrev Word (width : Nat) := Fin (2^width)

def word (width value : Nat) : Word width :=
  ⟨value%(2^width),Nat.mod_lt _ (Nat.two_pow_pos width)⟩

theorem word_value (width value : Nat) (hb : value<2^width) :
    (word width value).val=value := Nat.mod_eq_of_lt hb

theorem word_self {width : Nat} (value : Word width) : word width value.val=value :=
  Fin.ext (word_value width value.val value.isLt)

end DynamicLexBFS.PaperHashWords
