module
public import WordHashWordDyadicHistory
public import WordHashMultiplyShiftUniversal

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeededRequest
open WordHashLookupPacket WordHashArenaEpoch WordHashWordEpochHistory WordHashMultiplyShift

def Supplied {width : Nat} (property : Descriptor width → Prop) : Option (Descriptor width) → Prop
  | none => True
  | some descriptor => property descriptor

def Created {width : Nat} (property : Descriptor width → Prop) : Option (Bool × Descriptor width) → Prop
  | none => True
  | some (_,descriptor) => property descriptor

def Family {width : Nat} (descriptor : Descriptor width) : Prop :=
  ∃ bits,∃ good : 2≤bits ∧ bits<width,∃ seed : Seed width,
    descriptor.cap=2^bits ∧ ∀ key,(descriptor.hash key).val=
      (hash bits (by omega) (Nat.le_of_lt good.2) seed key).val

def make {width : Nat} (bits : Nat) (seed : Seed width) : Option (WordHashWordPreparation.Request width) :=
  if good : 2≤bits ∧ bits<width then
    some ⟨⟨2^bits,Nat.pow_lt_pow_right (by decide : 1<2) good.2⟩,
      hash bits (by omega) (Nat.le_of_lt good.2) seed⟩
  else none

def SupplyFamily {width : Nat} : Option (Descriptor width) → Prop
  | none => True
  | some descriptor => Family descriptor

def CreationFamily {width : Nat} : Option (Bool × Descriptor width) → Prop
  | none => True
  | some (_,descriptor) => Family descriptor

def CatalogFamily {width : Nat} (catalog : Catalog width) : Prop :=
  ∀ epoch descriptor,catalog epoch=some descriptor → Family descriptor

theorem make_family {width : Nat} (bits : Nat) (seed : Seed width) :
    SupplyFamily ((make bits seed).map WordHashWordPreparation.decode) := by
  unfold make
  split
  · rename_i good
    exact ⟨bits,good,seed,rfl,fun _=>rfl⟩
  · exact True.intro

theorem make_supplies {width : Nat} (bits : Nat) (left right : Seed width) :
    WordHashArenaSlotController.Supplies ((make bits left).map WordHashWordPreparation.decode)
      ((make bits right).map WordHashWordPreparation.decode) := by
  unfold make
  split
  · rfl
  · exact True.intro

def initialHash {width : Nat} (seed : Seed width) : Word width → Fin 4 :=
  if hw : 2<width then hash 2 (by omega) (by omega) seed else fun _=>⟨0,by decide⟩

theorem initial_family {width : Nat} (seed : Seed width) (hw : 2<width) : Family ⟨4,initialHash seed⟩ := by
  refine ⟨2,⟨by decide,hw⟩,seed,rfl,?_⟩
  intro key
  simp only [initialHash,hw,dite_eq_left]

theorem initial_catalog_family {width : Nat} (seed : Seed width) (hw : 2<width) :
    CatalogFamily (initialCatalog (initialHash seed)) := by
  intro epoch descriptor he
  by_cases hz : epoch=0
  · simp only [initialCatalog,hz,ite_true] at he
    have hd:=Option.some.inj he
    rw [←hd]
    exact initial_family seed hw
  · simp only [initialCatalog,hz,ite_false] at he
    cases he

theorem record_family {width : Nat} (next : Nat) (creation : Option (Bool × Descriptor width)) (catalog : Catalog width)
    (hc : CatalogFamily catalog) (hb : CreationFamily creation) : CatalogFamily (recordCatalog next creation catalog) := by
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

theorem arena_width {width : Nat} (limit : Word width) (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) : 2<width := by
  by_cases hh : 2<width
  · exact hh
  · have hp:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : width≤2)
    change 2^width≤4 at hp
    omega

abbrev Input (width : Nat) := WordHashResizeMode.Edit width × Nat × Seed width

def encode {width : Nat} (inputs : List (Input width)) :=
  inputs.map (fun input=>(input.1,make input.2.1 input.2.2))

theorem encoded_family {width : Nat} (inputs : List (Input width)) :
    ∀ input∈encode inputs,SupplyFamily (input.2.map WordHashWordPreparation.decode) := by
  intro input hi
  rcases List.mem_map.mp hi with ⟨original,ho,rfl⟩
  exact make_family original.2.1 original.2.2

abbrev Spec (width : Nat) := Nat × Seed width
abbrev SeedCatalog (width : Nat) := Nat → Option (Spec width)

def Matches {width : Nat} (spec : Spec width) (descriptor : Descriptor width) : Prop :=
  ∃ good : 2≤spec.1 ∧ spec.1<width,descriptor.cap=2^spec.1 ∧ ∀ key,(descriptor.hash key).val=
    (hash spec.1 (by omega) (Nat.le_of_lt good.2) spec.2 key).val

theorem make_matches {width : Nat} (bits : Nat) (seed : Seed width) :
    Supplied (Matches (bits,seed)) ((make bits seed).map WordHashWordPreparation.decode) := by
  unfold make
  split
  · rename_i good
    exact ⟨good,rfl,fun _=>rfl⟩
  · exact True.intro

def BoundCatalog {width : Nat} (catalog : Catalog width) (specs : SeedCatalog width) : Prop :=
  ∀ epoch descriptor,catalog epoch=some descriptor → ∃ spec,specs epoch=some spec ∧ Matches spec descriptor

def recordSpecs {width : Nat} (next : Nat) (creation : Option (Bool × Descriptor width)) (spec : Spec width) (specs : SeedCatalog width) : SeedCatalog width :=
  match creation with
  | none => specs
  | some _ => fun epoch=>if epoch=next then some spec else specs epoch

theorem record_bindings {width : Nat} (next : Nat) (creation : Option (Bool × Descriptor width))
    (spec : Spec width) (catalog : Catalog width) (specs : SeedCatalog width)
    (hc : BoundCatalog catalog specs) (hb : Created (Matches spec) creation) :
    BoundCatalog (recordCatalog next creation catalog) (recordSpecs next creation spec specs) := by
  intro epoch descriptor he
  cases creation with
  | none => exact hc epoch descriptor he
  | some value =>
    rcases value with ⟨lane,created⟩
    by_cases hn : epoch=next
    · simp only [recordCatalog,hn,ite_true] at he
      have hd:=Option.some.inj he
      refine ⟨spec,by simp only [recordSpecs,hn,ite_true],?_⟩
      rw [←hd]
      exact hb
    · simp only [recordCatalog,hn,ite_false] at he
      simpa only [recordSpecs,hn,ite_false] using hc epoch descriptor he

def initialSpecs {width : Nat} (seed : Seed width) : SeedCatalog width :=
  fun epoch=>if epoch=0 then some (2,seed) else none

theorem initial_bindings {width : Nat} (seed : Seed width) (hw : 2<width) :
    BoundCatalog (initialCatalog (initialHash seed)) (initialSpecs seed) := by
  intro epoch descriptor he
  by_cases hz : epoch=0
  · simp only [initialCatalog,hz,ite_true] at he
    have hd:=Option.some.inj he
    refine ⟨(2,seed),by simp only [initialSpecs,hz,ite_true],?_⟩
    rw [←hd]
    refine ⟨⟨by change 2≤2;decide,hw⟩,rfl,?_⟩
    intro key
    simp only [initialHash,hw,dite_eq_left]
  · simp only [initialCatalog,hz,ite_false] at he
    cases he

end DynamicLexBFS.WordHashSeededRequest
