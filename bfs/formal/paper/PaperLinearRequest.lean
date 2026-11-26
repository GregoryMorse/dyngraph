module
public import PaperRowCounter
public import PaperRowUpdate

@[expose] public section

/-! Closed word-RAM requests. Hash routing, probes, edits and counter updates
are paid. No semantic record list is an argument of the executed procedure. -/
namespace DynamicLexBFS.PaperLinearRequest
open PaperHashBuckets PaperHashChain PaperBucketRows PaperRowLookup PaperRowCounter PaperRowUpdate
open PaperAffineHash PaperLinearCursor PaperVerifierMeter

structure Local where
  table : Table
  count : Nat
  answer : Option Nat

def expectedTable {width : Nat} (index : Nat → Nat) (table : Table) : Action width → Table
  | .get _ => table
  | .put k v => stored index table k.val v.val
  | .erase k => erased index table k.val

def request {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat)
    (action : Action width) : Result Local :=
  let address := route c seed (key action)
  let observed := lookupList (table address) (key action)
  match action with
  | .get _ => ⟨⟨table,count,observed.value⟩,observed.words+256,observed.requests⟩
  | .put k v =>
    let out := eraseList (table address) k.val
    ⟨⟨write table address ((k.val,v.val)::out.value),nextCount count action observed.value,none⟩,
      observed.words+out.words+512,observed.requests+out.requests⟩
  | .erase k =>
    let out := eraseList (table address) k.val
    ⟨⟨write table address out.value,nextCount count action observed.value,none⟩,
      observed.words+out.words+512,observed.requests+out.requests⟩

theorem table_refines {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat) (action : Action width) :
    (request c seed table count action).value.table=expectedTable (route c seed) table action := by
  cases action <;> simp only [request,key,expectedTable,erased,stored,(erase_refines _ _).1]

theorem counter_refines {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat) (action : Action width) :
    (request c seed table count action).value.count=
      nextCount count action (lookupList (table (route c seed (key action))) (key action)).value := by
  cases action <;> rfl

theorem request_rows {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat)
    (records : List Entry) (action : Action width) (hm : Rows (route c seed) table records) :
    Rows (route c seed) (request c seed table count action).value.table (after records action) := by
  rw [table_refines]
  cases action with
  | get k => exact hm
  | put k v => exact put_rows (route c seed) table records k.val v.val hm
  | erase k => exact erase_rows (route c seed) table records k.val hm

theorem request_count {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat)
    (records : List Entry) (action : Action width) (hm : Rows (route c seed) table records)
    (hn : (records.map Prod.fst).Nodup) (hc : count=records.length) :
    (request c seed table count action).value.count=(after records action).length := by
  rw [counter_refines,rows_lookup (route c seed) table records hm hn (key action),hc]
  exact count_correct records hn action

theorem request_answer {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat)
    (records : List Entry) (action : Action width) (hm : Rows (route c seed) table records)
    (hn : (records.map Prod.fst).Nodup) :
    (request c seed table count action).value.answer=reply records action := by
  cases action with
  | get k => exact rows_lookup (route c seed) table records hm hn k.val
  | put k v => rfl
  | erase k => rfl

theorem request_bound {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat) (action : Action width) :
    units (request c seed table count action)≤2048*((table (route c seed (key action))).length+1) := by
  have hget := (lookup_refines (table (route c seed (key action))) (key action)).2
  have hedit := (erase_refines (table (route c seed (key action))) (key action)).2
  cases action <;> simp only [request,key,units] at hget hedit ⊢ <;> omega

end DynamicLexBFS.PaperLinearRequest
