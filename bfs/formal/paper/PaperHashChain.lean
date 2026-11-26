module
public import PaperHashUniversal
public import PaperHashBuckets
public import PaperVerifierMeter

@[expose] public section

/-! S04.expectation: concrete separate chaining on a direct-address head
array. A call reads only its selected chain. All chain walks/copies are paid.
Word multiplication means low-word multiplication, followed by a logical
right shift; this is an explicit word-RAM primitive, not arbitrary Nat time. -/
namespace DynamicLexBFS.PaperHashChain
open PaperHashWords PaperHashMultiplyShift PaperHashBuckets PaperVerifierMeter
variable {width bits : Nat}

abbrev Table := Nat → List Entry

def hashKey (hw : 0<width) (hb : bits≤width) (seed : Seed width) (key : Nat) : Nat :=
  (hash bits hw hb seed (word width key)).val

def hashCall (hw : 0<width) (hb : bits≤width) (seed : Seed width) (key : Nat) : Result Nat :=
  ⟨hashKey hw hb seed key,16,0⟩

theorem hash_call_range (hw : 0<width) (hb : bits≤width) (seed : Seed width) (key : Nat) :
    (hashCall hw hb seed key).value<2^bits ∧ units (hashCall hw hb seed key)=16 :=
  ⟨(hash bits hw hb seed (word width key)).isLt,rfl⟩

def Model (index : Nat → Nat) (table : Table) (records : List Entry) : Prop :=
  ∀ b, table b=records.filter (fun entry => decide (index entry.1=b))

def write (table : Table) (b : Nat) (row : List Entry) : Table := fun i => if i=b then row else table i
def dropRecords (key : Nat) (records : List Entry) : List Entry := records.filter (fun entry => decide (entry.1≠key))
def putRecords (key value : Nat) (records : List Entry) : List Entry := (key,value)::dropRecords key records

def lookupList : List Entry → Nat → Result (Option Nat)
  | [],_ => ⟨none,64,0⟩
  | (key,value)::rest,query => if key=query then ⟨some value,64,0⟩ else
      let tail := lookupList rest query
      ⟨tail.value,tail.words+64,tail.requests⟩

theorem lookup_refines (records : List Entry) (key : Nat) :
    (lookupList records key).value=lookup records key ∧ units (lookupList records key) ≤ 128*(records.length+1) := by
  induction records with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons pair rest ih =>
    rcases pair with ⟨k,v⟩
    by_cases he : k=key
    · exact ⟨by simp only [lookupList,lookup,ite_eq_left he],by simp only [lookupList,ite_eq_left he,units,List.length_cons]; omega⟩
    · refine ⟨by simp only [lookupList,lookup,ite_eq_right he,ih.1],?_⟩
      simp only [lookupList,ite_eq_right he,units,List.length_cons]; simp only [units] at ih; omega

def eraseList : List Entry → Nat → Result (List Entry)
  | [],_ => ⟨[],64,0⟩
  | (key,value)::rest,query =>
    let tail := eraseList rest query
    ⟨if key=query then tail.value else (key,value)::tail.value,tail.words+64,tail.requests⟩

theorem erase_refines (records : List Entry) (key : Nat) :
    (eraseList records key).value=dropRecords key records ∧ units (eraseList records key) ≤ 128*(records.length+1) := by
  induction records with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons pair rest ih =>
    rcases pair with ⟨k,v⟩
    by_cases he : k=key <;>
      refine ⟨by simp [eraseList,ih.1,dropRecords,he],?_⟩ <;>
      simp only [eraseList,units,List.length_cons] <;> simp only [units] at ih <;> omega

def get (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key : Nat) : Result (Option Nat) :=
  let hashed := hashCall hw hb seed key
  let out := lookupList (table hashed.value) key
  ⟨out.value,hashed.words+out.words+64,hashed.requests+out.requests⟩

def erase (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key : Nat) : Result Table :=
  let hashed := hashCall hw hb seed key
  let out := eraseList (table hashed.value) key
  ⟨write table hashed.value out.value,hashed.words+out.words+64,hashed.requests+out.requests⟩

def put (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key value : Nat) : Result Table :=
  let hashed := hashCall hw hb seed key
  let out := eraseList (table hashed.value) key
  ⟨write table hashed.value ((key,value)::out.value),hashed.words+out.words+128,hashed.requests+out.requests⟩

theorem get_bound (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key : Nat) :
    units (get hw hb seed table key) ≤ 512*((table (hashKey hw hb seed key)).length+1) := by
  have h := (lookup_refines (table (hashKey hw hb seed key)) key).2
  simp only [get,hashCall,units]; simp only [units] at h; omega

theorem erase_bound (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key : Nat) :
    units (erase hw hb seed table key) ≤ 512*((table (hashKey hw hb seed key)).length+1) := by
  have h := (erase_refines (table (hashKey hw hb seed key)) key).2
  simp only [erase,hashCall,units]; simp only [units] at h; omega

theorem put_bound (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (key value : Nat) :
    units (put hw hb seed table key value) ≤ 512*((table (hashKey hw hb seed key)).length+1) := by
  have h := (erase_refines (table (hashKey hw hb seed key)) key).2
  simp only [put,hashCall,units]; simp only [units] at h; omega

theorem drop_filter (index : Nat → Nat) (records : List Entry) (key b : Nat) :
    (dropRecords key records).filter (fun entry => decide (index entry.1=b))=
      if b=index key then dropRecords key (records.filter (fun entry => decide (index entry.1=b)))
      else records.filter (fun entry => decide (index entry.1=b)) := by
  by_cases hb : b=index key
  · simp only [dropRecords,ite_eq_left hb,List.filter_filter]
    apply List.filter_congr
    intro entry _
    exact Bool.and_comm _ _
  · simp only [dropRecords,ite_eq_right hb,List.filter_filter]
    apply List.filter_congr
    intro entry _
    by_cases hk : entry.1=key
    · simp [hk,Ne.symm hb]
    · simp [hk]

theorem get_correct (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (records : List Entry) (key : Nat)
    (hm : Model (hashKey hw hb seed) table records) : (get hw hb seed table key).value=lookup records key := by
  have h := (lookup_refines (table (hashKey hw hb seed key)) key).1
  simp only [get,hashCall,h]
  rw [hm]
  exact lookup_bucket (hashKey hw hb seed) records key

theorem erase_correct (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (records : List Entry) (key : Nat)
    (hm : Model (hashKey hw hb seed) table records) :
    Model (hashKey hw hb seed) (erase hw hb seed table key).value (dropRecords key records) := by
  have h := (erase_refines (table (hashKey hw hb seed key)) key).1
  have htable : ∀ b, table b=records.filter (fun entry => decide (hashKey hw hb seed entry.1=b)) := hm
  intro b
  simp only [erase,hashCall,write,h,drop_filter]
  by_cases he : b=hashKey hw hb seed key <;> simp [he,htable]

theorem put_correct (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (records : List Entry) (key value : Nat)
    (hm : Model (hashKey hw hb seed) table records) :
    Model (hashKey hw hb seed) (put hw hb seed table key value).value (putRecords key value records) := by
  have h := (erase_refines (table (hashKey hw hb seed key)) key).1
  have htable : ∀ b, table b=records.filter (fun entry => decide (hashKey hw hb seed entry.1=b)) := hm
  intro b
  simp only [put,hashCall,write,h,putRecords,List.filter_cons,drop_filter]
  by_cases he : b=hashKey hw hb seed key
  · simp [he,htable]
  · simp [he,Ne.symm he,htable]

inductive Action (width : Nat) where
  | get (key : Word width)
  | put (key value : Word width)
  | erase (key : Word width)

def key : Action width → Nat
  | .get k | .put k _ | .erase k => k.val

def after (records : List Entry) : Action width → List Entry
  | .get _ => records
  | .put k v => putRecords k.val v.val records
  | .erase k => dropRecords k.val records

def reply (records : List Entry) : Action width → Option Nat
  | .get k => lookup records k.val
  | _ => none

def step (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) : Action width → Result (Table × Option Nat)
  | .get k => let out := get hw hb seed table k.val; ⟨(table,out.value),out.words+64,out.requests⟩
  | .put k v => let out := put hw hb seed table k.val v.val; ⟨(out.value,none),out.words+64,out.requests⟩
  | .erase k => let out := erase hw hb seed table k.val; ⟨(out.value,none),out.words+64,out.requests⟩

theorem step_correct (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (records : List Entry)
    (action : Action width) (hm : Model (hashKey hw hb seed) table records) :
    Model (hashKey hw hb seed) (step hw hb seed table action).value.1 (after records action) ∧
    (step hw hb seed table action).value.2=reply records action := by
  cases action with
  | get k => exact ⟨hm,get_correct hw hb seed table records k.val hm⟩
  | put k v => exact ⟨put_correct hw hb seed table records k.val v.val hm,rfl⟩
  | erase k => exact ⟨erase_correct hw hb seed table records k.val hm,rfl⟩

theorem step_bound (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (action : Action width) :
    units (step hw hb seed table action) ≤ 1024*((table (hashKey hw hb seed (key action))).length+1) := by
  cases action with
  | get k => have h := get_bound hw hb seed table k.val; simp only [step,key,units]; simp only [units] at h; omega
  | put k v => have h := put_bound hw hb seed table k.val v.val; simp only [step,key,units]; simp only [units] at h; omega
  | erase k => have h := erase_bound hw hb seed table k.val; simp only [step,key,units]; simp only [units] at h; omega

end DynamicLexBFS.PaperHashChain
