module
public import PaperLinearRequest
public import PaperAffineQuery

@[expose] public section

/-! Same-program request/resize composition. The old input invariant is
represented contents, count, capacity and word fields, never a next state
or expected-cost field. All subsequent invariants are derived. -/
namespace DynamicLexBFS.PaperLinearDictionary
open PaperHashBuckets PaperHashChain PaperBucketRows PaperHashHistory
open PaperAffineHash PaperLinearCursor PaperLinearPolicy PaperLinearRequest PaperAffineQuery PaperRowCounter PaperVerifierMeter

structure State where
  cursor : Cursor
  table : Table
  count : Nat

structure Model {width : Nat} (seed : Seed width) (state : State) (records : List Entry) : Prop where
  valid : Valid state.cursor
  cap_eq : capacity state.cursor=max 1 state.count
  count_eq : state.count=records.length
  rows : Rows (route state.cursor seed) state.table records
  words : WellFormed width records

def step {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat)
    (action : Action width) : Result (State × Option Nat) :=
  let first := request c seed table count action
  let repaired := repair c seed first.value.table first.value.count
  ⟨(⟨choose c first.value.count,repaired.value,first.value.count⟩,first.value.answer),
    first.words+repaired.words+256,first.requests+repaired.requests⟩

theorem step_correct {width : Nat} (seed : Seed width) (state : State) (records : List Entry)
    (action : Action width) (hm : Model seed state records) (hb : state.cursor.bits+2≤width) :
    Model seed (step state.cursor seed state.table state.count action).value.1 (after records action) ∧
      (step state.cursor seed state.table state.count action).value.1.cursor=
        choose state.cursor (after records action).length ∧
      (step state.cursor seed state.table state.count action).value.1.count=(after records action).length ∧
      (step state.cursor seed state.table state.count action).value.2=reply records action := by
  have hr := request_rows state.cursor seed state.table state.count records action hm.rows
  have hn := request_count state.cursor seed state.table state.count records action hm.rows hm.words.1 hm.count_eq
  have ha := after_one records hm.words.1 action
  have hold := hm.count_eq
  have hc := choose_capacity state.cursor hm.valid state.count
    (request state.cursor seed state.table state.count action).value.count hm.cap_eq (by omega) (by omega)
  have hmodel : Model seed (step state.cursor seed state.table state.count action).value.1 (after records action) := by
    refine ⟨choose_valid state.cursor hm.valid _,hc,hn,?_,after_wellFormed records action hm.words⟩
    exact repair_correct state.cursor hm.valid hb seed
      (request state.cursor seed state.table state.count action).value.table (after records action)
      (request state.cursor seed state.table state.count action).value.count hr
  refine ⟨hmodel,?_,hn,
    request_answer state.cursor seed state.table state.count records action hm.rows hm.words.1⟩
  simp only [step,hn]

theorem room_bits {width : Nat} (seed : Seed width) (state : State) (records : List Entry)
    (hm : Model seed state records) (hw : 2≤width) (hr : records.length<2^(width-2)) : state.cursor.bits+2≤width := by
  have hp := Nat.two_pow_pos (width-2)
  have hc : capacity state.cursor≤2^(width-2) := by rw [hm.cap_eq,hm.count_eq];omega
  by_cases hb : state.cursor.bits+2≤width
  · exact hb
  · have he : width-2+1≤state.cursor.bits := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1≤2) he
    simp only [Nat.pow_succ] at hpow
    unfold capacity at hc
    omega

theorem request_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry) (action : Action width)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (hf : WellFormed width records)
    (hs : capacity c=max 1 records.length) :
    mean (fun seed => units (request c seed (tables seed) records.length action))≤16384*samples width := by
  have hkey : key action<2^width := by cases action <;> exact Fin.isLt _
  have hload := post_load c hc records.length records.length hs (by omega)
  have hr := row_mean (width:=width) c hc (by omega) tables records (key action) hm hkey hf hload
  have ht := mean_mono (fun seed => units (request c seed (tables seed) records.length action))
    (fun seed => 2048*(((tables seed) (route c seed (key action))).length+1)) (by
      intro seed;exact request_bound c seed (tables seed) records.length action)
  rw [mean_scale,mean_add,mean_constant] at ht
  omega

theorem step_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry) (action : Action width)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (hf : WellFormed width records)
    (hs : capacity c=max 1 records.length) :
    mean (fun seed => units (step c seed (tables seed) records.length action))≤65536*samples width := by
  have hreq := request_mean c hc hb tables records action hm hf hs
  let nextTables := fun seed => (request c seed (tables seed) records.length action).value.table
  have hrows : ∀ seed,Rows (route c seed) (nextTables seed) (after records action) := by
    intro seed;exact request_rows c seed (tables seed) records.length records action (hm seed)
  have hcount : ∀ seed,(request c seed (tables seed) records.length action).value.count=(after records action).length := by
    intro seed;exact request_count c seed (tables seed) records.length records action (hm seed) hf.1 rfl
  have hadj := after_one records hf.1 action
  have hresize := repair_mean (width:=width) c hc hb nextTables (after records action) records.length
    (after records action).length hrows rfl hs hadj.1 hadj.2
  have he : (fun seed => units (step c seed (tables seed) records.length action))=
      (fun seed => units (request c seed (tables seed) records.length action)+
        units (repair c seed (nextTables seed) (after records action).length)+256) := by
    funext seed
    simp only [step,units,hcount seed,nextTables]
    omega
  rw [he,mean_add,mean_add,mean_constant]
  omega

theorem replies_seed_independent {width : Nat} (first second : Seed width) (left right : State)
    (records : List Entry) (action : Action width) (hl : Model first left records) (hr : Model second right records)
    (hbl : left.cursor.bits+2≤width) (hbr : right.cursor.bits+2≤width) :
    (step left.cursor first left.table left.count action).value.2=
      (step right.cursor second right.table right.count action).value.2 :=
  (step_correct first left records action hl hbl).2.2.2.trans (step_correct second right records action hr hbr).2.2.2.symm

end DynamicLexBFS.PaperLinearDictionary
