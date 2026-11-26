module
public import PaperRowLookup

@[expose] public section

namespace DynamicLexBFS.PaperRowCounter
open PaperHashBuckets PaperHashChain PaperRowLookup

theorem erase_absent (records : List Entry) (key : Nat) (ha : key∉records.map Prod.fst) :
    dropRecords key records=records := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have he : entry.1≠key := by intro h;apply ha;rw [←h];exact List.mem_cons_self
    have ht : key∉rest.map Prod.fst := by intro h;exact ha (List.mem_cons_of_mem _ h)
    simpa [dropRecords,he] using congrArg (List.cons entry) (ih ht)

theorem erase_count (records : List Entry) (key : Nat) (hn : (records.map Prod.fst).Nodup) :
    (dropRecords key records).length+(if lookup records key=none then 0 else 1)=records.length := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have hp := List.nodup_cons.mp hn
    by_cases he : entry.1=key
    · have ha : key∉rest.map Prod.fst := by rw [←he];exact hp.1
      have hd : dropRecords key (entry::rest)=dropRecords key rest := by simp [dropRecords,he]
      rw [hd,erase_absent rest key ha]
      simp [lookup,he]
    · have ht := ih hp.2
      have hd : dropRecords key (entry::rest)=entry::dropRecords key rest := by simp [dropRecords,he]
      have hl : lookup (entry::rest) key=lookup rest key := by simp [lookup,he]
      rw [hd,hl]
      simp only [List.length_cons]
      omega

def nextCount {width : Nat} (old : Nat) (action : Action width) (observed : Option Nat) : Nat :=
  match action with
  | .get _ => old
  | .put _ _ => if observed=none then old+1 else old
  | .erase _ => if observed=none then old else old-1

theorem count_correct {width : Nat} (records : List Entry) (hn : (records.map Prod.fst).Nodup)
    (action : Action width) : nextCount records.length action (lookup records (key action))=(after records action).length := by
  cases action with
  | get k => rfl
  | put k v =>
    have hc := erase_count records k.val hn
    by_cases he : lookup records k.val=none <;>
      simp only [nextCount,key,after,putRecords,List.length_cons,he,ite_true,ite_false] <;>
      simp only [he,ite_true,ite_false] at hc <;> omega
  | erase k =>
    have hc := erase_count records k.val hn
    by_cases he : lookup records k.val=none <;>
      simp only [nextCount,key,after,he,ite_true,ite_false] <;>
      simp only [he,ite_true,ite_false] at hc <;> omega

theorem count_one {width : Nat} (old : Nat) (action : Action width) (observed : Option Nat) :
    old≤nextCount old action observed+1 ∧ nextCount old action observed≤old+1 := by
  cases action <;> unfold nextCount <;> repeat (first | split | omega)

theorem after_one {width : Nat} (records : List Entry) (hn : (records.map Prod.fst).Nodup) (action : Action width) :
    records.length≤(after records action).length+1 ∧ (after records action).length≤records.length+1 := by
  have h := count_one records.length action (lookup records (key action))
  rw [count_correct records hn action] at h
  exact h

end DynamicLexBFS.PaperRowCounter
