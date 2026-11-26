module
public import PaperWordKeys

@[expose] public section

namespace DynamicLexBFS.PaperWordStore
open PaperHashBuckets PaperHashChain PaperWordKeys

def update (store : Nat → Option Nat) (key : Nat) (value : Option Nat) : Nat → Option Nat :=
  fun query => if query=key then value else store query

theorem lookup_erase (records : List Entry) (key query : Nat) :
    lookup (dropRecords key records) query=if query=key then none else lookup records query := by
  by_cases hq : query=key
  · subst query
    rw [ite_eq_left rfl]
    exact (PaperRowLookup.none_iff _ key).mpr (PaperHashHistory.drop_absent key records)
  · rw [ite_eq_right hq]
    induction records with
    | nil => rfl
    | cons entry rest ih =>
      by_cases he : entry.1=key
      · have hd : dropRecords key (entry::rest)=dropRecords key rest := by simp [dropRecords,he]
        have hr : entry.1≠query := by omega
        rw [hd,lookup,ite_eq_right hr,ih]
      · have hd : dropRecords key (entry::rest)=entry::dropRecords key rest := by simp [dropRecords,he]
        rw [hd]
        change (if entry.1=query then some entry.2 else lookup (dropRecords key rest) query)=
          (if entry.1=query then some entry.2 else lookup rest query)
        rw [ih]

theorem lookup_put (records : List Entry) (key value query : Nat) :
    lookup (putRecords key value records) query=if query=key then some value else lookup records query := by
  by_cases he : query=key
  · simp [putRecords,lookup,he]
  · have hr : key≠query := Ne.symm he
    simp [putRecords,lookup,lookup_erase,he,hr]

theorem after_lookup {width : Nat} (records : List Entry) (action : Action width) (query : Nat) :
    lookup (after records action) query=
      match action with
      | .get _ => lookup records query
      | .put k v => update (lookup records) k.val (some v.val) query
      | .erase k => update (lookup records) k.val none query := by
  cases action with
  | get k => rfl
  | put k v => exact lookup_put records k.val v.val query
  | erase k => exact lookup_erase records k.val query

theorem update_other (store : Nat → Option Nat) (key : Nat) (value : Option Nat) (query : Nat) (he : query≠key) :
    update store key value query=store query := ite_eq_right he

def edit (width : Nat) (key : PaperHashWords.Word width) (value : Option Nat) : Action width :=
  match value with | none => .erase key | some v => .put key (PaperHashWords.word width v)

theorem edit_lookup {width : Nat} (records : List Entry) (key : PaperHashWords.Word width) (value : Option Nat)
    (hv : ∀ v,value=some v → v<2^width) (query : Nat) :
    lookup (after records (edit width key value)) query=update (lookup records) key.val value query := by
  cases value with
  | none => exact lookup_erase records key.val query
  | some v =>
    rw [after_lookup]
    simp only [edit,PaperHashWords.word_value width v (hv v rfl)]

end DynamicLexBFS.PaperWordStore
