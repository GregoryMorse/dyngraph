module
public import PaperLinearPolicy

@[expose] public section

/-! S04 dictionary dependency: unordered physical rows have the same replies
as the unique-key semantic records. No response is a caller contract. -/
namespace DynamicLexBFS.PaperRowLookup
open PaperHashBuckets PaperHashChain PaperBucketRows

theorem none_iff (records : List Entry) (key : Nat) :
    lookup records key=none ↔ key∉records.map Prod.fst := by
  induction records with
  | nil => simp [lookup]
  | cons entry rest ih =>
    by_cases he : entry.1=key
    · simp [lookup,he]
    · simpa [lookup,he,Ne.symm he] using ih

theorem some_mem (records : List Entry) (key value : Nat) (h : lookup records key=some value) :
    (key,value)∈records := by
  induction records with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨k,v⟩
    by_cases he : k=key
    · have hv : v=value := by simpa only [lookup,ite_eq_left he,Option.some.injEq] using h
      subst k;subst v;exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa only [lookup,ite_eq_right he] using h))

theorem of_mem (records : List Entry) (key value : Nat) (hn : (records.map Prod.fst).Nodup)
    (hm : (key,value)∈records) : lookup records key=some value := by
  induction records with
  | nil => cases hm
  | cons entry rest ih =>
    have hp := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | ht
    · subst entry;simp only [lookup,ite_true]
    · have he : entry.1≠key := by
        intro hk
        exact hp.1 (by rw [hk];exact List.mem_map.mpr ⟨(key,value),ht,rfl⟩)
      simpa only [lookup,ite_eq_right he] using ih hp.2 ht

theorem permutation (left right : List Entry) (hp : left.Perm right)
    (hn : (right.map Prod.fst).Nodup) (key : Nat) : lookup left key=lookup right key := by
  cases hl : lookup left key with
  | none =>
    have ha := (none_iff left key).mp hl
    have hb : key∉right.map Prod.fst := by
      intro hk
      obtain ⟨entry,he,hkey⟩ := List.mem_map.mp hk
      exact ha (List.mem_map.mpr ⟨entry,hp.mem_iff.mpr he,hkey⟩)
    exact ((none_iff right key).mpr hb).symm
  | some value => exact (of_mem right key value hn (hp.mem_iff.mp (some_mem left key value hl))).symm

theorem filter_unique (records : List Entry) (p : Entry → Bool) (hn : (records.map Prod.fst).Nodup) :
    ((records.filter p).map Prod.fst).Nodup := by
  exact List.Sublist.nodup (List.Sublist.map Prod.fst (List.filter_sublist (p:=p))) hn

theorem rows_lookup (index : Nat → Nat) (table : Table) (records : List Entry)
    (hm : Rows index table records) (hn : (records.map Prod.fst).Nodup) (key : Nat) :
    (lookupList (table (index key)) key).value=lookup records key := by
  rw [(lookup_refines _ _).1]
  have hp := permutation (table (index key)) (records.filter (fun entry => decide (index entry.1=index key)))
    (hm (index key)) (filter_unique records _ hn) key
  exact hp.trans (lookup_bucket index records key)

end DynamicLexBFS.PaperRowLookup
