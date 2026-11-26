module
public import WordHashHitCursor

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArrayKeys
open WordHashLookupPacket

def keys {width : Nat} (records : List (WordHashGlobalBuild.Entry width)) : List Nat :=
  (WordHashLogicalRecords.logical records).map Prod.fst

structure Model {width : Nat} (state : WordHashGlobalBuild.State width) (names : List Nat) : Prop where
  present : ∀ (index : Nat) (record : WordHashLookupPacketExec.Record width),
    (state.data[index]?).getD none=some record → record.key.val∈names
  unique : ∀ (first second : Nat) (left right : WordHashLookupPacketExec.Record width),
    (state.data[first]?).getD none=some left → (state.data[second]?).getD none=some right →
      left.key.val=right.key.val → first=second

theorem seed_model (width capacity buckets : Nat) :
    Model (WordHashGlobalBuild.seed width capacity buckets) [] := by
  have hn : ∀ index : Nat,((WordHashGlobalBuild.seed width capacity buckets).data[index]?).getD none=none := by
    intro index
    simp only [WordHashGlobalBuild.seed,Array.getElem?_replicate]
    split <;> rfl
  constructor
  · intro index record hs;rw [hn] at hs;cases hs
  · intro first second left right hs _ _;rw [hn] at hs;cases hs

theorem add_model (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : WordHashGlobalBuild.State width) (entry : WordHashGlobalBuild.Entry width) (names : List Nat)
    (hm : Model state names) (hi : state.count<state.data.size) (hf : entry.1.val∉names) :
    Model (WordHashGlobalBuild.add hash state entry) (entry.1.val::names) := by
  let added : WordHashLookupPacketExec.Record width :=
    ⟨entry.1,entry.2,WordHashGlobalBuild.head state (hash entry.1)⟩
  constructor
  · intro index record hs
    change ((state.data.setIfInBounds state.count (some added))[index]?).getD none=some record at hs
    by_cases he : index=state.count
    · subst index
      rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hs
      have hv := Option.some.inj hs;subst record
      exact List.mem_cons_self
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm he)] at hs
      exact List.mem_cons_of_mem _ (hm.present index record hs)
  · intro first second left right hl hr he
    change ((state.data.setIfInBounds state.count (some added))[first]?).getD none=some left at hl
    change ((state.data.setIfInBounds state.count (some added))[second]?).getD none=some right at hr
    by_cases hfirst : first=state.count
    · subst first
      by_cases hsecond : second=state.count
      · exact hsecond.symm
      · rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hl
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hsecond)] at hr
        have hv := Option.some.inj hl;subst left
        have hp := hm.present second right hr
        exact False.elim (hf (he.symm ▸ hp))
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hfirst)] at hl
      by_cases hsecond : second=state.count
      · subst second
        rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hr
        have hv := Option.some.inj hr;subst right
        have hp := hm.present first left hl
        exact False.elim (hf (he ▸ hp))
      · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hsecond)] at hr
        exact hm.unique first second left right hl hr he

theorem move_head (name : Nat) (remaining previous : List Nat)
    (hn : (name::(remaining++previous)).Nodup) :
    (remaining++name::previous).Nodup := by
  have hp := List.nodup_cons.mp hn
  have ht := List.nodup_append.mp hp.2
  have hf : name∉previous := by intro hm;exact hp.1 (List.mem_append_right remaining hm)
  refine List.nodup_append.mpr ⟨ht.1,List.nodup_cons.mpr ⟨hf,ht.2.1⟩,?_⟩
  intro left hl right hr he
  rcases List.mem_cons.mp hr with hr | hr
  · have hm : name∈remaining := by rw [←hr,←he];exact hl
    exact hp.1 (List.mem_append_left previous hm)
  · exact ht.2.2 left hl right hr he

theorem build_model (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (names : List Nat) (hm : Model state names)
    (hc : state.count+records.length≤state.data.size) (hn : (keys records++names).Nodup) :
    Model (WordHashGlobalTable.build hash records state) ((keys records).reverse++names) := by
  induction records generalizing state names with
  | nil => simpa only [WordHashGlobalTable.build,keys,WordHashLogicalRecords.logical,List.map_nil,
      List.reverse_nil,List.nil_append] using hm
  | cons entry rest ih =>
    change (entry.1.val::(keys rest++names)).Nodup at hn
    have hp := List.nodup_cons.mp hn
    have hf : entry.1.val∉names := by intro h;exact hp.1 (List.mem_append_right (keys rest) h)
    have hi : state.count<state.data.size := by simp only [List.length_cons] at hc;omega
    have hm' := add_model width buckets hash state entry names hm hi hf
    have hc' : (WordHashGlobalBuild.add hash state entry).count+rest.length≤
        (WordHashGlobalBuild.add hash state entry).data.size := by
      change state.count+1+rest.length≤(state.data.setIfInBounds state.count _).size
      rw [Array.size_setIfInBounds]
      simp only [List.length_cons] at hc;omega
    have h := ih (WordHashGlobalBuild.add hash state entry) (entry.1.val::names) hm' hc'
      (move_head entry.1.val (keys rest) names hn)
    change Model (WordHashGlobalTable.build hash rest (WordHashGlobalBuild.add hash state entry))
      ((entry.1.val::keys rest).reverse++names)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h

theorem source_model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hn : (keys records).Nodup) :
    Model (WordHashReservedTable.source width capacity buckets hash records) (keys records).reverse := by
  have h := build_model width buckets hash records (WordHashGlobalBuild.seed width capacity buckets) []
    (seed_model width capacity buckets)
    (by simp only [WordHashGlobalBuild.seed,Array.size_replicate];omega)
    (by simpa only [List.append_nil] using hn)
  simpa only [WordHashReservedTable.source,List.append_nil] using h

theorem heap_unique (width : Nat) (state : WordHashGlobalBuild.State width) (names : List Nat)
    (hm : Model state names) (first second : Nat) (left right : WordHashLinkedLookup.Node)
    (hl : WordHashSharedHeap.heap state.data first=some left)
    (hr : WordHashSharedHeap.heap state.data second=some right) (he : left.key=right.key) :
    first=second := by
  have hf : first≠0 := by intro hz;subst first;simp only [WordHashSharedHeap.heap,ite_true] at hl;cases hl
  have hs : second≠0 := by intro hz;subst second;simp only [WordHashSharedHeap.heap,ite_true] at hr;cases hr
  simp only [WordHashSharedHeap.heap,hf,hs,ite_false] at hl hr
  cases hleft : (state.data[first-1]?).getD none with
  | none => simp only [hleft,Option.map_none] at hl;cases hl
  | some l =>
    cases hright : (state.data[second-1]?).getD none with
    | none => simp only [hright,Option.map_none] at hr;cases hr
    | some r =>
      simp only [hleft,Option.map_some] at hl
      simp only [hright,Option.map_some] at hr
      have hla := Option.some.inj hl
      have hra := Option.some.inj hr
      rw [←hla,←hra] at he
      have hi := hm.unique (first-1) (second-1) l r hleft hright he
      omega

end DynamicLexBFS.WordHashArrayKeys
