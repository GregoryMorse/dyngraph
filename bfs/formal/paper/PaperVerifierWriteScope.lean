module
public import PaperVerifierWordTable

@[expose] public section

/-! A proved write-footprint rule for the existing mathematical request
language. Reads can inspect any key. The property below is checked against
actual request constructors and is instantiated for each verifier program. -/
namespace DynamicLexBFS.PaperVerifierWriteScope
open PaperHashBuckets PaperHashChain PaperWordStore PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind

def Allowed {width : Nat} (region : Nat → Prop) : Action width → Prop
  | .get _ => True
  | .put k _ | .erase k => region k.val

def Writes {width : Nat} {α : Type} (region : Nat → Prop) : Program width α → Prop
  | .halt _ _ => True
  | .ask action _ next => Allowed region action ∧ ∀ answer,Writes region (next answer)

def Region (bits tag owner : Nat) (q : Nat) : Prop := ∃ v,v<2^bits ∧ q=pack bits tag owner v

theorem charge_writes {width : Nat} {α : Type} (region : Nat → Prop) (extra : Nat) (p : Program width α)
    (hp : Writes region p) : Writes region (charge extra p) := by
  cases p <;> exact hp

theorem bind_writes {width : Nat} {α β : Type} (region : Nat → Prop) (p : Program width α)
    (next : α → Program width β) (hp : Writes region p) (hn : ∀ answer,Writes region (next answer)) :
    Writes region (bind p next) := by
  induction p with
  | halt answer words => exact charge_writes region words (next answer) (hn answer)
  | ask action words cont ih =>
    exact ⟨hp.1,fun reply => ih reply (hp.2 reply)⟩

theorem meaning_frame {width : Nat} {α : Type} (region : Nat → Prop) (p : Program width α)
    (records : List Entry) (c : Cursor) (q : Nat) (hp : Writes region p) (hq : ¬region q) :
    lookup (meaning p c records).records q=lookup records q := by
  induction p generalizing c records with
  | halt answer words => rfl
  | ask action words next ih =>
    change lookup (meaning (next (reply records action)) (PaperLinearPolicy.choose c (after records action).length) (after records action)).records q=_
    rw [ih (reply records action) (after records action) (PaperLinearPolicy.choose c (after records action).length) (hp.2 _)]
    cases action with
    | get k => rfl
    | put k value =>
      have hn : q≠k.val := by intro he;apply hq;rw [he];exact hp.1
      rw [after_lookup]
      exact update_other _ _ _ _ hn
    | erase k =>
      have hn : q≠k.val := by intro he;apply hq;rw [he];exact hp.1
      rw [after_lookup]
      exact update_other _ _ _ _ hn

theorem action_region {width : Nat} (bits tag owner v : Nat) (value : Option Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits) :
    Allowed (Region bits tag owner) (PaperVerifierWordTable.action width bits tag owner v value) := by
  cases value <;> simp only [PaperVerifierWordTable.action,edit,Allowed] <;>
    rw [PaperVerifierWordTable.key_value bits tag owner v hw ht ho hv] <;> exact ⟨v,hv,rfl⟩

theorem read_writes {width : Nat} (bits tag owner v : Nat) (region : Nat → Prop) :
    Writes region (PaperVerifierWordTable.read width bits tag owner v) := ⟨True.intro,fun _ => True.intro⟩

theorem write_writes {width : Nat} (bits tag owner v : Nat) (value : Option Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordTable.write width bits tag owner v value) :=
  ⟨action_region bits tag owner v value hw ht ho hv,fun _ => True.intro⟩

theorem other_region (bits tag owner tag' owner' q : Nat) (ho : owner<2^bits) (ho' : owner'<2^bits)
    (hq : q<2^bits) (hne : tag'≠tag ∨ owner'≠owner) : ¬Region bits tag owner (pack bits tag' owner' q) := by
  rintro ⟨v,hv,he⟩
  have hp := pack_injective bits tag' owner' q tag owner v ho' hq ho hv he
  exact hne.elim (fun h => h hp.1) (fun h => h hp.2.1)

end DynamicLexBFS.PaperVerifierWriteScope
