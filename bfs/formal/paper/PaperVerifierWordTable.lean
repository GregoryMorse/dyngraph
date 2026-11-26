module
public import PaperRequestBind
public import PaperVerifierCompare

@[expose] public section

/-! Actual single-word scratch-table requests. The tag/owner are explicit
namespaces in the existing shared dictionary, not function-valued payloads.
Counts relates precisely the keys a client may query. -/
namespace DynamicLexBFS.PaperVerifierWordTable
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor PaperRequestProgram

def action (width bits tag owner v : Nat) (value : Option Nat) := edit width (key width bits tag owner v) value

def read (width bits tag owner v : Nat) : Program width (Option Nat) :=
  .ask (.get (key width bits tag owner v)) 64 (fun answer => .halt answer 0)

def write (width bits tag owner v : Nat) (value : Option Nat) : Program width Unit :=
  .ask (action width bits tag owner v value) 64 (fun _ => .halt () 0)

def Counts (bits tag owner : Nat) (domain : Nat → Prop) (records : List Entry) (counts : Nat → Nat) : Prop :=
  ∀ v,domain v → lookup records (pack bits tag owner v)=some (counts v)

theorem key_value {width : Nat} (bits tag owner v : Nat) (hw : 2*bits+3≤width)
    (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits) :
    (key width bits tag owner v).val=pack bits tag owner v :=
  PaperWordKeys.key_value width 3 bits tag owner v ht ho hv hw

theorem read_meaning {width : Nat} (bits tag owner v : Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits) :
    meaning (read width bits tag owner v) c records=
      ⟨lookup records (pack bits tag owner v),records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [read,meaning,reply]
  rw [key_value bits tag owner v hw ht ho hv] <;> rfl

theorem write_meaning {width : Nat} (bits tag owner v : Nat) (value : Option Nat) (records : List Entry) (c : Cursor) :
    meaning (write width bits tag owner v value) c records=
      ⟨(),after records (action width bits tag owner v value),
        PaperLinearPolicy.choose c (after records (action width bits tag owner v value)).length,64,1⟩ := by rfl

theorem write_lookup {width : Nat} (bits tag owner v : Nat) (value : Option Nat) (records : List Entry) (q : Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits) (hq : q<2^bits)
    (hvalue : ∀ n,value=some n → n<2^width) :
    lookup (after records (action width bits tag owner v value)) (pack bits tag owner q)=
      if q=v then value else lookup records (pack bits tag owner q) := by
  rw [action,edit_lookup records (key width bits tag owner v) value hvalue,
    key_value bits tag owner v hw ht ho hv]
  by_cases he : q=v
  · subst q;simp only [update,ite_true]
  · have hk : pack bits tag owner q≠pack bits tag owner v := by
      intro h;exact he (pack_injective bits tag owner q tag owner v ho hq ho hv h).2.2
    rw [update_other _ _ _ _ hk,ite_eq_right he]

theorem write_frame {width : Nat} (bits tag owner v : Nat) (value : Option Nat) (records : List Entry) (q : Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits)
    (hvalue : ∀ n,value=some n → n<2^width) (hq : q≠pack bits tag owner v) :
    lookup (after records (action width bits tag owner v value)) q=lookup records q := by
  rw [action,edit_lookup records (key width bits tag owner v) value hvalue,
    key_value bits tag owner v hw ht ho hv]
  exact update_other _ _ _ _ hq

theorem write_counts {width : Nat} (bits tag owner v n : Nat) (domain : Nat → Prop)
    (records : List Entry) (counts : Nat → Nat) (hm : Counts bits tag owner domain records counts)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hn : n<2^bits) :
    Counts bits tag owner domain (after records (action width bits tag owner v (some n))) (TreeBagCompare.put counts v n) := by
  have hn' : n<2^width := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  intro q hq
  rw [write_lookup bits tag owner v (some n) records q hw ht ho hv (hd q hq)
    (by intro m he;cases he;exact hn')]
  by_cases he : q=v
  · simp only [TreeBagCompare.put,ite_eq_left he]
  · simp only [TreeBagCompare.put,ite_eq_right he,hm q hq]

end DynamicLexBFS.PaperVerifierWordTable
