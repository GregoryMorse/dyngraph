module
public import WordHashBufferFootprint

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArena
open WordHashLookupPacket

structure State (width : Nat) where
  first : Word width
  second : Word width
  memory : Word width → Word width

def get {width : Nat} (state : State width) (slot : Bool) : Word width :=
  if slot then state.second else state.first

def assign {width : Nat} (state : State width) (slot : Bool) (value : Word width) : State width :=
  if slot then {state with second:=value} else {state with first:=value}

def Valid {width : Nat} (limit : Nat) (state : State width) : Prop :=
  state.first.val≤limit ∧ state.second.val≤limit

def words {width : Nat} (state : State width) : Nat := 7*(state.first.val+state.second.val)+2

def vacant {width : Nat} (state : State width) : Option Bool :=
  if state.first.val=0 then some false else if state.second.val=0 then some true else none

def reserve {width : Nat} (limit requested : Nat) (state : State width) : Option (State width × Bool) :=
  if 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width then
    match vacant state with
    | none => none
    | some slot => some (assign state slot (word width requested),slot)
  else none

def release {width : Nat} (state : State width) (slot : Bool) : State width :=
  assign state slot (word width 0)

theorem assign_get {width : Nat} (state : State width) (slot query : Bool) (value : Word width) :
    get (assign state slot value) query=if query=slot then value else get state query := by
  cases slot <;> cases query <;> rfl

theorem vacant_free {width : Nat} (state : State width) (slot : Bool) (hv : vacant state=some slot) :
    (get state slot).val=0 := by
  by_cases hf : state.first.val=0
  · simp only [vacant,hf,ite_true] at hv
    have he:=Option.some.inj hv;subst slot
    exact hf
  · by_cases hs : state.second.val=0
    · simp only [vacant,hf,hs,ite_false,ite_true] at hv
      have he:=Option.some.inj hv;subst slot
      exact hs
    · simp only [vacant,hf,hs,ite_false] at hv;cases hv

theorem vacant_full {width : Nat} (state : State width) :
    vacant state=none ↔ state.first.val≠0 ∧ state.second.val≠0 := by
  by_cases hf : state.first.val=0 <;> by_cases hs : state.second.val=0 <;> simp [vacant,hf,hs]

theorem reserve_correct {width : Nat} (limit requested : Nat) (state next : State width) (slot : Bool)
    (hv : Valid limit state) (hr : reserve limit requested state=some (next,slot)) :
    0<requested ∧ requested≤limit ∧ 14*limit+7<2^width ∧
      Valid limit next ∧ (get state slot).val=0 ∧ (get next slot).val=requested ∧
      (∀ other,other≠slot → get next other=get state other) ∧
      next.memory=state.memory ∧ words next=words state+7*requested := by
  by_cases hg : 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width
  · unfold reserve at hr
    rw [ite_eq_left hg] at hr
    cases hc : vacant state with
    | none => rw [hc] at hr;cases hr
    | some chosen =>
      rw [hc] at hr
      have he:=Option.some.inj hr
      have hs : chosen=slot :=congrArg Prod.snd he
      subst slot
      have hn : assign state chosen (word width requested)=next :=congrArg Prod.fst he
      subst next
      have hz:=vacant_free state chosen hc
      have hw : (word width requested).val=requested := word_value width requested (by omega)
      refine ⟨hg.1,hg.2.1,hg.2.2,?_,hz,?_,?_,?_,?_⟩
      · cases chosen <;> simp [assign,Valid,hw] <;> exact (by rcases hv with ⟨hfirst,hsecond⟩;omega)
      · rw [assign_get,ite_eq_left rfl,hw]
      · intro other hne;rw [assign_get,ite_eq_right hne]
      · cases chosen <;> rfl
      · cases chosen with
        | false =>
          change state.first.val=0 at hz
          change 7*((word width requested).val+state.second.val)+2=7*(state.first.val+state.second.val)+2+7*requested
          rw [hw];omega
        | true =>
          change state.second.val=0 at hz
          change 7*(state.first.val+(word width requested).val)+2=7*(state.first.val+state.second.val)+2+7*requested
          rw [hw];omega
  · simp only [reserve,hg,ite_false] at hr;cases hr

theorem reserve_available {width : Nat} (limit requested : Nat) (state : State width)
    (hg : 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width)
    (hf : state.first.val=0 ∨ state.second.val=0) :
    ∃ next slot,reserve limit requested state=some (next,slot) := by
  by_cases hfirst : state.first.val=0
  · exact ⟨assign state false (word width requested),false,by simp [reserve,hg,vacant,hfirst]⟩
  · have hsecond : state.second.val=0 := hf.resolve_left hfirst
    exact ⟨assign state true (word width requested),true,by simp [reserve,hg,vacant,hfirst,hsecond]⟩

theorem reserve_rejected {width : Nat} (limit requested : Nat) (state : State width) :
    reserve limit requested state=none ↔
      ¬(0<requested ∧ requested≤limit ∧ 14*limit+7<2^width) ∨
        (state.first.val≠0 ∧ state.second.val≠0) := by
  constructor
  · intro hr
    by_cases hg : 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width
    · cases hc : vacant state with
      | none => exact Or.inr ((vacant_full state).mp hc)
      | some slot => simp only [reserve,ite_eq_left hg,hc] at hr;cases hr
    · exact Or.inl hg
  · intro hr
    rcases hr with hg | hf
    · simp only [reserve,ite_eq_right hg]
    · have hc:=(vacant_full state).mpr hf
      by_cases hg : 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width
      · simp only [reserve,ite_eq_left hg,hc]
      · simp only [reserve,ite_eq_right hg]

theorem release_correct {width : Nat} (limit : Nat) (state : State width) (slot : Bool)
    (hv : Valid limit state) :
    Valid limit (release state slot) ∧ (get (release state slot) slot).val=0 ∧
      (∀ other,other≠slot → get (release state slot) other=get state other) ∧
      (release state slot).memory=state.memory ∧
      words (release state slot)+7*(get state slot).val=words state := by
  have hw:=word_value width 0 (Nat.two_pow_pos width)
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases slot <;> simp [release,assign,Valid,hw] <;> rcases hv with ⟨hf,hs⟩ <;> omega
  · rw [release,assign_get,ite_eq_left rfl,hw]
  · intro other hne;rw [release,assign_get,ite_eq_right hne]
  · cases slot <;> rfl
  · cases slot <;> simp [release,assign,get,words,hw] <;> omega

def base (limit : Nat) (slot : Bool) : Nat := if slot then 1+7*limit else 1

def Owns {width : Nat} (limit : Nat) (state : State width) (slot : Bool) (address : Nat) : Prop :=
  base limit slot≤address ∧ address<base limit slot+7*(get state slot).val

theorem owned_finite {width : Nat} (limit : Nat) (state : State width) (slot : Bool) (address : Nat)
    (hv : Valid limit state) (hw : 14*limit+7<2^width) (ho : Owns limit state slot address) :
    0<address ∧ address<2^width := by
  cases slot <;> simp [Owns,base,get] at ho <;> rcases hv with ⟨hf,hs⟩ <;> omega

theorem owned_disjoint {width : Nat} (limit : Nat) (state : State width) (left right : Bool) (address : Nat)
    (hv : Valid limit state) (hne : left≠right) (hl : Owns limit state left address) :
    ¬Owns limit state right address := by
  cases left <;> cases right
  · exact False.elim (hne rfl)
  · simp [Owns,base,get] at hl ⊢;rcases hv with ⟨hf,hs⟩;omega
  · simp [Owns,base,get] at hl ⊢;rcases hv with ⟨hf,hs⟩;omega
  · exact False.elim (hne rfl)

theorem vacant_empty {width : Nat} (limit : Nat) (state : State width) (slot : Bool)
    (hz : (get state slot).val=0) (address : Nat) : ¬Owns limit state slot address := by
  simp only [Owns,hz,Nat.mul_zero,Nat.add_zero];omega

end DynamicLexBFS.WordHashArena
