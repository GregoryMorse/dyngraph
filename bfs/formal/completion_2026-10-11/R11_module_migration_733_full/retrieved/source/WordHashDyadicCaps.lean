module
public import WordHashWordCallEpochHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashDyadicCaps
open WordHashLookupPacket WordHashArenaMode WordHashArenaEpoch

def Dyadic (capacity : Nat) : Prop := ∃ bits,2≤bits ∧ capacity=2^bits

theorem four_dyadic : Dyadic 4 := ⟨2,by decide,rfl⟩

theorem target_dyadic (count capacity destination : Nat) (hc : Dyadic capacity)
    (ht : WordHashLazySchedule.target count capacity=some destination) : Dyadic destination := by
  obtain ⟨bits,hbits,rfl⟩:=hc
  have hfour : 4≤2^bits:=Nat.pow_le_pow_right (by decide : 0<2) hbits
  change WordHashMigrationBatch.target count (2^bits)=some destination at ht
  unfold WordHashMigrationBatch.target at ht
  by_cases hg : count=2^bits
  · rw [ite_eq_left hg] at ht
    have hd : destination=max 4 (2*2^bits):=(Option.some.inj ht).symm
    refine ⟨bits+1,by omega,?_⟩
    rw [hd,Nat.max_eq_right (by omega),Nat.pow_succ]
    omega
  · rw [ite_eq_right hg] at ht
    by_cases hs : 8≤2^bits ∧ 4*count≤2^bits
    · rw [ite_eq_left hs] at ht
      have hthree : 3≤bits:=by
        by_cases hh : 3≤bits
        · exact hh
        · have he : bits=2:=by omega
          have heq:=hs.1
          rw [he] at heq
          change 8≤4 at heq
          omega
      have hd : destination=2^bits/2:=(Option.some.inj ht).symm
      have hp : 2^bits=2^(bits-1)*2:=by
        rw [←Nat.pow_succ]
        congr 1
        omega
      exact ⟨bits-1,by omega,by rw [hd,hp,Nat.mul_div_cancel _ (by decide : 0<2)]⟩
    · rw [ite_eq_right hs] at ht;cases ht

def StateDyadic {width : Nat} (state : State width) : Prop :=
  match state.layout with
  | .single cap _ _ => Dyadic cap
  | .active oldCap newCap _ _ _ _ => Dyadic oldCap ∧ Dyadic newCap

theorem normalize_dyadic {width : Nat} (state : State width) (hd : StateDyadic state) :
    StateDyadic (normalize state) := by
  cases hl : state.layout with
  | single cap hash slot => simpa only [normalize,hl] using hd
  | active oc nc oh nh os ns =>
    have hh : Dyadic oc ∧ Dyadic nc:=by simpa only [StateDyadic,hl] using hd
    by_cases hz : state.count.val=0
    · simpa only [normalize,hl,hz,ite_true,StateDyadic] using hh.2
    · simpa only [normalize,hl,hz,ite_false] using hd

def CatalogCaps {width : Nat} (limit : Nat) (catalog : Catalog width) : Prop :=
  ∀ epoch descriptor,catalog epoch=some descriptor → Dyadic descriptor.cap ∧ descriptor.cap≤limit

def CreationCaps {width : Nat} (limit : Nat) : Option (Bool × Descriptor width) → Prop
  | none => True
  | some (_,descriptor) => Dyadic descriptor.cap ∧ descriptor.cap≤limit

theorem tagged_state_dyadic {width : Nat} (limit : Nat) (catalog : Catalog width) (names : Names) (state : State width)
    (hc : CatalogCaps limit catalog) (ht : Tagged catalog names state) : StateDyadic state := by
  cases hl : state.layout with
  | single cap hash slot =>
    have hh : catalog (names slot)=some ⟨cap,hash⟩:=by simpa only [Tagged,hl] using ht
    simpa only [StateDyadic,hl] using (hc _ _ hh).1
  | active oc nc oh nh os ns =>
    have hh : catalog (names os)=some ⟨oc,oh⟩ ∧ catalog (names ns)=some ⟨nc,nh⟩:=by simpa only [Tagged,hl] using ht
    simpa only [StateDyadic,hl] using (show Dyadic oc ∧ Dyadic nc from ⟨(hc _ _ hh.1).1,(hc _ _ hh.2).1⟩)

theorem record_caps {width : Nat} (limit next : Nat) (creation : Option (Bool × Descriptor width)) (catalog : Catalog width)
    (hc : CatalogCaps limit catalog) (hb : CreationCaps limit creation) : CatalogCaps limit (recordCatalog next creation catalog) := by
  intro epoch descriptor he
  cases creation with
  | none => exact hc epoch descriptor he
  | some value =>
    rcases value with ⟨lane,created⟩
    by_cases hn : epoch=next
    · simp only [recordCatalog,hn,ite_true] at he
      have hd:=Option.some.inj he
      rw [←hd]
      exact hb
    · simp only [recordCatalog,hn,ite_false] at he
      exact hc epoch descriptor he

theorem initial_catalog_caps {width : Nat} (limit : Nat) (hash : Word width → Fin 4) (hl : 4≤limit) :
    CatalogCaps limit (WordHashWordEpochHistory.initialCatalog hash) := by
  intro epoch descriptor he
  by_cases hz : epoch=0
  · simp only [WordHashWordEpochHistory.initialCatalog,hz,ite_true] at he
    have hd:=Option.some.inj he
    rw [←hd]
    exact ⟨four_dyadic,hl⟩
  · simp only [WordHashWordEpochHistory.initialCatalog,hz,ite_false] at he
    cases he

theorem descriptor_bits {width : Nat} (limit : Word width) (capacity : Nat) (hd : Dyadic capacity) (hb : capacity≤limit.val) :
    ∃ bits,2≤bits ∧ bits<width ∧ capacity=2^bits := by
  obtain ⟨bits,hbits,he⟩:=hd
  refine ⟨bits,hbits,?_,he⟩
  have hl:=limit.isLt
  have hp : 2^bits<2^width:=by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hp

end DynamicLexBFS.WordHashDyadicCaps
