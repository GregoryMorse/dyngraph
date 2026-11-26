module
public import PaperWordStore
public import PaperRecordingLinks

@[expose] public section

/-! Two finite tagged pointer fields. The default is either the query address
or a fixed sentinel, matching the member/outer source heaps. Default writes
erase entries. Heap identity separates independent lists. -/
namespace DynamicLexBFS.PaperIndexedWordModel
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore

def tag : Bool → Nat | false => 4 | true => 5
def field (heap : IndexedLinks.Heap Nat) (back : Bool) : Nat → Nat := if back then heap.prev else heap.next
def set (heap : IndexedLinks.Heap Nat) (back : Bool) (address value : Nat) : IndexedLinks.Heap Nat :=
  if back then ⟨heap.next,IndexedLinks.write heap.prev address value⟩
  else ⟨IndexedLinks.write heap.next address value,heap.prev⟩
def stored (base : Option Nat) (address value : Nat) : Option Nat := if value=base.getD address then none else some value
def getKey (width bits row : Nat) (back : Bool) (v : Nat) := key width bits (tag back) row v
def putAction (width bits row : Nat) (base : Option Nat) (back : Bool) (v value : Nat) : Action width :=
  edit width (getKey width bits row back v) (stored base v value)

def Rep (bits row : Nat) (base : Option Nat) (records : List Entry) (heap : IndexedLinks.Heap Nat) : Prop :=
  ∀ back v,v<2^bits → (lookup records (pack bits (tag back) row v)).getD (base.getD v)=field heap back v
def Closed (bits : Nat) (heap : IndexedLinks.Heap Nat) : Prop :=
  ∀ back v,v<2^bits → field heap back v<2^bits

theorem tag_bound (back : Bool) : tag back<2^3 := by cases back <;> decide
theorem tag_injective (a b : Bool) (he : tag a=tag b) : a=b := by cases a <;> cases b <;> simp_all [tag]

theorem field_set (heap : IndexedLinks.Heap Nat) (back : Bool) (address value : Nat) (dir : Bool) (v : Nat) :
    field (set heap back address value) dir v=if dir=back ∧ v=address then value else field heap dir v := by
  cases back <;> cases dir
  · by_cases he : v=address <;> simp [field,set,IndexedLinks.write,he]
  · simp [field,set]
  · simp [field,set]
  · by_cases he : v=address <;> simp [field,set,IndexedLinks.write,he]

def empty (base : Option Nat) : IndexedLinks.Heap Nat := ⟨fun v => base.getD v,fun v => base.getD v⟩

theorem empty_rep (bits row : Nat) (base : Option Nat) : Rep bits row base [] (empty base) := by
  intro back v hv;cases back <;> rfl
theorem empty_closed (bits : Nat) (base : Option Nat) (hb : ∀ n,base=some n → n<2^bits) : Closed bits (empty base) := by
  intro back v hv
  cases base with
  | none => cases back <;> exact hv
  | some n => cases back <;> exact hb n rfl

theorem set_closed (bits : Nat) (heap : IndexedLinks.Heap Nat) (back : Bool) (v value : Nat)
    (hc : Closed bits heap) (hv : value<2^bits) : Closed bits (set heap back v value) := by
  intro dir q hq
  rw [field_set]
  split
  · exact hv
  · exact hc dir q hq

theorem key_value {width : Nat} (bits row : Nat) (back : Bool) (v : Nat)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) :
    (getKey width bits row back v).val=pack bits (tag back) row v :=
  PaperWordKeys.key_value width 3 bits (tag back) row v (tag_bound back) hr hv hw

theorem read_value {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry) (heap : IndexedLinks.Heap Nat)
    (back : Bool) (v : Nat) (hm : Rep bits row base records heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hv : v<2^bits) :
    (reply records (.get (getKey width bits row back v))).getD (base.getD v)=field heap back v := by
  change (lookup records (getKey width bits row back v).val).getD (base.getD v)=_
  rw [key_value bits row back v hw hr hv]
  exact hm back v hv

theorem put_rep {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry) (heap : IndexedLinks.Heap Nat)
    (back : Bool) (v value : Nat) (hm : Rep bits row base records heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hv : v<2^bits) (hvalue : value<2^bits) :
    Rep bits row base (after records (putAction width bits row base back v value)) (set heap back v value) := by
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
  have hval : ∀ n,stored base v value=some n → n<2^width := by
    intro n hn
    by_cases he : value=base.getD v
    · simp only [stored,he,ite_true] at hn;cases hn
    · simp only [stored,he,ite_false] at hn;have heq := Option.some.inj hn;omega
  intro dir q hq
  rw [putAction,edit_lookup records (getKey width bits row back v) (stored base v value) hval,
    key_value bits row back v hw hr hv,field_set]
  by_cases he : dir=back ∧ q=v
  · obtain ⟨rfl,rfl⟩ := he
    simp only [update,ite_true]
    by_cases heq : value=base.getD q
    · simp [stored,heq]
    · simp [stored,heq]
  · have hk : pack bits (tag dir) row q≠pack bits (tag back) row v := by
      intro heq
      have ht := pack_injective bits (tag dir) row q (tag back) row v hr hq hr hv heq
      exact he ⟨tag_injective dir back ht.1,ht.2.2⟩
    rw [update_other _ _ _ _ hk,ite_eq_right he]
    exact hm dir q hq

theorem put_frame {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry) (back : Bool) (v value query : Nat)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) (hvalue : value<2^bits)
    (hq : query≠pack bits (tag back) row v) :
    lookup (after records (putAction width bits row base back v value)) query=lookup records query := by
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
  have hval : ∀ n,stored base v value=some n → n<2^width := by
    intro n hn
    by_cases he : value=base.getD v
    · simp only [stored,he,ite_true] at hn;cases hn
    · simp only [stored,he,ite_false] at hn;have heq := Option.some.inj hn;omega
  rw [putAction,edit_lookup records (getKey width bits row back v) (stored base v value) hval query,
    key_value bits row back v hw hr hv]
  exact update_other _ _ _ _ hq

structure WordDomain (width bits row : Nat) (base : Option Nat) (heap : IndexedLinks.Heap Nat) : Prop where
  base_words : ∀ n,base=some n → n<2^width
  pointer_words : ∀ back v,v<2^bits → field heap back v<2^width
  key_words : ∀ back v,v<2^bits → pack bits (tag back) row v<2^width

theorem word_domain (width bits row : Nat) (base : Option Nat) (heap : IndexedLinks.Heap Nat)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hb : ∀ n,base=some n → n<2^bits) (hc : Closed bits heap) :
    WordDomain width bits row base heap := by
  have hp := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
  exact ⟨fun n hn => Nat.lt_of_lt_of_le (hb n hn) hp,
    fun back v hv => Nat.lt_of_lt_of_le (hc back v hv) hp,
    fun back v hv => pack_bound width 3 bits (tag back) row v (tag_bound back) hr hv hw⟩

end DynamicLexBFS.PaperIndexedWordModel
