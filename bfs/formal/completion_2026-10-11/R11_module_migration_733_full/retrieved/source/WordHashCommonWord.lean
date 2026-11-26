module
public import WordHashCompiledDispatch
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonWord
open WordHashLookupPacket (Word word word_value)

theorem power_mono {small large : Nat} (h : small≤large) : 2^small≤2^large :=
  Nat.pow_le_pow_right (by decide) h

def embed {small large : Nat} (h : small≤large) (value : Word small) : Word large :=
  ⟨value.val,Nat.lt_of_lt_of_le value.isLt (power_mono h)⟩

def lower (small : Nat) {large : Nat} (value : Word large) : Word small := word small value.val

theorem embed_value {small large : Nat} (h : small≤large) (value : Word small) : (embed h value).val=value.val := rfl

theorem embed_word {small large : Nat} (h : small≤large) (value : Word small) :
    embed h value=word large value.val := by
  apply Fin.ext
  exact (word_value large value.val (Nat.lt_of_lt_of_le value.isLt (power_mono h))).symm

theorem lower_embed {small large : Nat} (h : small≤large) (value : Word small) : lower small (embed h value)=value := by
  apply Fin.ext
  exact word_value small value.val value.isLt

theorem embed_injective {small large : Nat} (h : small≤large) {left right : Word small}
    (same : embed h left=embed h right) : left=right := by
  have hv:=congrArg (fun value : Word large=>value.val) same
  exact Fin.ext hv

theorem embed_equal {small large : Nat} (h : small≤large) (left right : Word small) :
    (embed h left=embed h right) ↔ left=right :=
  ⟨embed_injective h,congrArg (embed h)⟩

theorem embed_less {small large : Nat} (h : small≤large) (left right : Word small) :
    (embed h left).val<(embed h right).val ↔ left.val<right.val := Iff.rfl

-- Every operation below is over the common words. The low-bit mask restores
-- the original narrower data arithmetic; there is no call to a typed evaluator.
def mask (small : Nat) {large : Nat} (value : Word large) : Word large :=
  word large (value.val &&& (2^small-1))

def add {width : Nat} (left right : Word width) : Word width := word width (left.val+right.val)
def multiply {width : Nat} (left right : Word width) : Word width := word width (left.val*right.val)
def subtract {width : Nat} (left right : Word width) : Word width :=
  if left.val<right.val then word width 0 else word width (left.val-right.val)

theorem mask_word {small large : Nat} (h : small≤large) (value : Nat) :
    mask small (word large value)=embed h (word small value) := by
  apply Fin.ext
  simp only [mask,word,embed,Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd value (Nat.pow_dvd_pow 2 h)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt value (Nat.two_pow_pos small)) (power_mono h))

theorem mask_embed {small large : Nat} (h : small≤large) (value : Word small) :
    mask small (embed h value)=embed h value := by
  calc
    _=mask small (word large value.val) := congrArg (mask small) (embed_word h value)
    _=embed h (word small value.val) := mask_word h _
    _=embed h value := congrArg (embed h) (Fin.ext (word_value small value.val value.isLt))

theorem subtract_eq {width : Nat} (left right : Word width) : subtract left right=word width (left.val-right.val) := by
  unfold subtract
  split
  · have hz : left.val-right.val=0 := by omega
    rw [hz]
  · rfl

theorem add_preserves {small large : Nat} (h : small≤large) (left right : Word small) :
    mask small (add (embed h left) (embed h right))=
      embed h (WordHashExpressionRegisters.calculate .add left right) := mask_word h _

theorem multiply_preserves {small large : Nat} (h : small≤large) (left right : Word small) :
    mask small (multiply (embed h left) (embed h right))=
      embed h (WordHashExpressionRegisters.calculate .multiply left right) := mask_word h _

theorem subtract_preserves {small large : Nat} (h : small≤large) (left right : Word small) :
    mask small (subtract (embed h left) (embed h right))=
      embed h (WordHashExpressionRegisters.calculate .subtract left right) := by
  rw [subtract_eq]
  exact mask_word h _

end DynamicLexBFS.WordHashCommonWord
