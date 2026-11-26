module
public import PaperRowLookup

@[expose] public section

/-! Pure selected-row specifications, instantiated by the executed chain
walks in PaperLinearRequest. Semantic record filters are not runtime scans. -/
namespace DynamicLexBFS.PaperRowUpdate
open PaperHashBuckets PaperHashChain PaperBucketRows

def erased (index : Nat → Nat) (table : Table) (key : Nat) : Table :=
  write table (index key) (dropRecords key (table (index key)))

def stored (index : Nat → Nat) (table : Table) (key value : Nat) : Table :=
  write table (index key) ((key,value)::dropRecords key (table (index key)))

theorem erase_rows (index : Nat → Nat) (table : Table) (records : List Entry) (key : Nat)
    (hm : Rows index table records) : Rows index (erased index table key) (dropRecords key records) := by
  intro b
  rw [drop_filter]
  by_cases hb : b=index key
  · subst b
    simpa only [erased,write,ite_true,dropRecords] using
      (hm (index key)).filter (fun entry => decide (entry.1≠key))
  · simpa only [erased,write,ite_eq_right hb] using hm b

theorem put_rows (index : Nat → Nat) (table : Table) (records : List Entry) (key value : Nat)
    (hm : Rows index table records) : Rows index (stored index table key value) (putRecords key value records) := by
  intro b
  by_cases hb : b=index key
  · subst b
    simpa only [stored,erased,write,ite_true,putRecords,List.filter_cons,decide_true] using
      (erase_rows index table records key hm (index key)).cons (key,value)
  · have hn : index key≠b := Ne.symm hb
    simpa only [stored,erased,write,ite_eq_right hb,putRecords,List.filter_cons,hn,decide_false,
      Bool.false_eq_true,ite_false] using erase_rows index table records key hm b

end DynamicLexBFS.PaperRowUpdate
