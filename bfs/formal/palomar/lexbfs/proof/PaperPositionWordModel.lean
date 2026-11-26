module
public import PaperWordStore
public import PaperPositionOps

@[expose] public section

namespace DynamicLexBFS.PaperPositionWordModel
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore

def Rep (bits : Nat) (records : List Entry) (cells : PositionStore.Store Nat) : Prop :=
  ∀ v,v<2^bits → lookup records (pack bits 3 0 v)=cells v

def action (width bits v : Nat) (value : Option Nat) : Action width :=
  edit width (key width bits 3 0 v) value

theorem edit_rep {width : Nat} (bits : Nat) (records : List Entry) (cells : PositionStore.Store Nat)
    (v : Nat) (value : Option Nat) (hr : Rep bits records cells) (hw : 2*bits+2≤width)
    (hv : v<2^bits) (hvalue : ∀ n,value=some n → n<2^width) :
    Rep bits (after records (action width bits v value)) (PositionStore.put cells v value) := by
  intro q hq
  rw [action,edit_lookup records (key width bits 3 0 v) value hvalue,
    key_value width 2 bits 3 0 v (by decide) (Nat.two_pow_pos bits) hv hw]
  by_cases he : q=v
  · subst q;simp only [update,PositionStore.put,ite_true]
  · have hn : pack bits 3 0 q≠pack bits 3 0 v := by
      intro hp;exact he (pack_injective bits 3 0 q 3 0 v (Nat.two_pow_pos bits) hq (Nat.two_pow_pos bits) hv hp).2.2
    rw [update_other _ _ _ _ hn,PositionStore.put,ite_eq_right he]
    exact hr q hq

theorem edit_frame {width : Nat} (bits : Nat) (records : List Entry) (v : Nat) (value : Option Nat)
    (query : Nat) (hw : 2*bits+2≤width) (hv : v<2^bits)
    (hvalue : ∀ n,value=some n → n<2^width) (hq : query≠pack bits 3 0 v) :
    lookup (after records (action width bits v value)) query=lookup records query := by
  rw [action,edit_lookup records (key width bits 3 0 v) value hvalue query,
    key_value width 2 bits 3 0 v (by decide) (Nat.two_pow_pos bits) hv hw]
  exact update_other _ _ _ _ hq

end DynamicLexBFS.PaperPositionWordModel
