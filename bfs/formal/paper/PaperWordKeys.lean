module
public import PaperLinearHistory

@[expose] public section

/-! Bounded tagged keys. Multiplication by 2^bits is a word shift; each
packing uses two shifts/adds, not unit-time arbitrary-precision arithmetic. -/
namespace DynamicLexBFS.PaperWordKeys
open PaperHashWords

def join (base high low : Nat) : Nat := base*high+low
def pack (bits tag owner slot : Nat) : Nat := join (2^bits) (join (2^bits) tag owner) slot

theorem join_low (base high low : Nat) (hl : low<base) : join base high low%base=low := by
  simp only [join,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt hl]

theorem join_high (base high low : Nat) (hb : 0<base) (hl : low<base) : join base high low/base=high := by
  rw [join,Nat.add_comm,Nat.add_mul_div_left low high hb,Nat.div_eq_of_lt hl,Nat.zero_add]

theorem join_injective (base a b c d : Nat) (hb : 0<base) (hbl : b<base) (hdl : d<base)
    (he : join base a b=join base c d) : a=c ∧ b=d := by
  have hh := congrArg (fun n => n/base) he
  have hl := congrArg (fun n => n%base) he
  rw [join_high base a b hb hbl,join_high base c d hb hdl] at hh
  rw [join_low base a b hbl,join_low base c d hdl] at hl
  exact ⟨hh,hl⟩

theorem pack_injective (bits t p v t' p' v' : Nat) (hp : p<2^bits) (hv : v<2^bits)
    (hp' : p'<2^bits) (hv' : v'<2^bits) (he : pack bits t p v=pack bits t' p' v') :
    t=t' ∧ p=p' ∧ v=v' := by
  have h := join_injective (2^bits) _ v _ v' (Nat.two_pow_pos bits) hv hv' he
  have hi := join_injective (2^bits) t p t' p' (Nat.two_pow_pos bits) hp hp' h.1
  exact ⟨hi.1,hi.2,h.2⟩

theorem pack_eq_iff (bits t p v t' p' v' : Nat) (hp : p<2^bits) (hv : v<2^bits)
    (hp' : p'<2^bits) (hv' : v'<2^bits) :
    pack bits t p v=pack bits t' p' v' ↔ t=t' ∧ p=p' ∧ v=v' := by
  constructor
  · exact pack_injective bits t p v t' p' v' hp hv hp' hv'
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem pack_tag_ne (bits t p v t' p' v' : Nat) (hp : p<2^bits) (hv : v<2^bits)
    (hp' : p'<2^bits) (hv' : v'<2^bits) (ht : t≠t') : pack bits t p v≠pack bits t' p' v' := by
  intro he
  exact ht (pack_injective bits t p v t' p' v' hp hv hp' hv' he).1

theorem join_bound (base high low limit : Nat) (hl : low<base) (hh : high<limit) :
    join base high low<base*limit := by
  have hm := Nat.mul_le_mul_left base (by omega : high+1≤limit)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  unfold join;omega

theorem pack_bound (width tagBits bits tag owner slot : Nat) (ht : tag<2^tagBits)
    (hp : owner<2^bits) (hv : slot<2^bits) (hw : 2*bits+tagBits≤width) : pack bits tag owner slot<2^width := by
  have hi := join_bound (2^bits) tag owner (2^tagBits) hp ht
  have ho := join_bound (2^bits) (join (2^bits) tag owner) slot (2^bits*2^tagBits) hv hi
  have he : 2^bits*(2^bits*2^tagBits)=2^(2*bits+tagBits) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
    congr 1;omega
  rw [he] at ho
  exact Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 1≤2) hw)

def key (width bits tag owner slot : Nat) : Word width := word width (pack bits tag owner slot)

theorem key_value (width tagBits bits tag owner slot : Nat) (ht : tag<2^tagBits)
    (hp : owner<2^bits) (hv : slot<2^bits) (hw : 2*bits+tagBits≤width) :
    (key width bits tag owner slot).val=pack bits tag owner slot :=
  word_value width _ (pack_bound width tagBits bits tag owner slot ht hp hv hw)

end DynamicLexBFS.PaperWordKeys
