module
public import PaperHashMean

@[expose] public section

/-! A real fixed-capacity dictionary edit/read history under ONE retained
uniform seed. Semantic records, queries and answers are seed-independent.
Load safety is a fixed-capacity input domain, not an expected-cost premise;
growth/shrink scheduling remains a separate explicitly open obligation. -/
namespace DynamicLexBFS.PaperHashHistory
open PaperHashWords PaperHashMultiplyShift PaperHashSums PaperHashBuckets PaperHashChain PaperHashMean PaperVerifierMeter
variable {width bits : Nat}

def WellFormed (width : Nat) (records : List Entry) : Prop :=
  (records.map Prod.fst).Nodup ∧ ∀ entry ∈ records, entry.1<2^width ∧ entry.2<2^width

theorem drop_subset (key : Nat) (records : List Entry) : dropRecords key records ⊆ records :=
  fun _ h => (List.mem_filter.mp h).1

theorem drop_absent (key : Nat) (records : List Entry) : key ∉ (dropRecords key records).map Prod.fst := by
  intro h
  obtain ⟨entry,he,hkey⟩ := List.mem_map.mp h
  have hn : entry.1≠key := of_decide_eq_true (List.mem_filter.mp he).2
  exact hn hkey

theorem drop_unique (key : Nat) (records : List Entry) (hn : (records.map Prod.fst).Nodup) :
    ((dropRecords key records).map Prod.fst).Nodup := by
  induction records with
  | nil => exact List.nodup_nil
  | cons pair rest ih =>
    have hparts := List.nodup_cons.mp hn
    have ht := ih hparts.2
    by_cases he : pair.1=key
    · simpa [dropRecords,he] using ht
    · have hh : pair.1 ∉ (dropRecords key rest).map Prod.fst := by
        intro hm
        obtain ⟨entry,hm,hk⟩ := List.mem_map.mp hm
        exact hparts.1 (List.mem_map.mpr ⟨entry,drop_subset key rest hm,hk⟩)
      simpa [dropRecords,he] using List.nodup_cons.mpr ⟨hh,ht⟩

theorem after_wellFormed (records : List Entry) (action : Action width) (hwf : WellFormed width records) :
    WellFormed width (after records action) := by
  cases action with
  | get k => exact hwf
  | erase k => exact ⟨drop_unique k.val records hwf.1,fun entry he => hwf.2 entry (drop_subset k.val records he)⟩
  | put k v =>
    refine ⟨List.nodup_cons.mpr ⟨drop_absent k.val records,drop_unique k.val records hwf.1⟩,?_⟩
    intro entry he
    rcases List.mem_cons.mp he with he | he
    · subst entry; exact ⟨k.isLt,v.isLt⟩
    · exact hwf.2 entry (drop_subset k.val records he)

def LoadSafe (bits : Nat) : List Entry → List (Action width) → Prop
  | records,[] => records.length≤2^bits
  | records,action::rest => records.length≤2^bits ∧ LoadSafe bits (after records action) rest

def finalRecords : List Entry → List (Action width) → List Entry
  | records,[] => records
  | records,action::rest => finalRecords (after records action) rest

def run (hw : 0<width) (hb : bits≤width) (seed : Seed width) : Table → List (Action width) → Result Table
  | table,[] => ⟨table,64,0⟩
  | table,action::rest =>
    let first := step hw hb seed table action
    let tail := run hw hb seed first.value.1 rest
    ⟨tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem run_correct (hw : 0<width) (hb : bits≤width) (seed : Seed width) (table : Table) (records : List Entry)
    (actions : List (Action width)) (hm : Model (hashKey hw hb seed) table records) (hf : WellFormed width records) :
    Model (hashKey hw hb seed) (run hw hb seed table actions).value (finalRecords records actions) ∧
    WellFormed width (finalRecords records actions) := by
  induction actions generalizing table records with
  | nil => exact ⟨hm,hf⟩
  | cons action rest ih =>
    have hs := (step_correct hw hb seed table records action hm).1
    exact ih (step hw hb seed table action).value.1 (after records action) hs (after_wellFormed records action hf)

theorem answers_seed_independent (hw : 0<width) (hb : bits≤width) (first second : Seed width)
    (left right : Table) (records : List Entry) (action : Action width)
    (hl : Model (hashKey hw hb first) left records) (hr : Model (hashKey hw hb second) right records) :
    (step hw hb first left action).value.2=(step hw hb second right action).value.2 :=
  (step_correct hw hb first left records action hl).2.trans (step_correct hw hb second right records action hr).2.symm

theorem run_mean (hw : 0<width) (hb : bits≤width) (tables : Nat → Table) (records : List Entry)
    (actions : List (Action width))
    (hm : ∀ raw, raw<2^(width-1) → Model (hashKey hw hb (seedAt width raw)) (tables raw) records)
    (hf : WellFormed width records) (hl : LoadSafe bits records actions) :
    total (2^(width-1)) (fun raw => units (run hw hb (seedAt width raw) (tables raw) actions)) ≤
      8192*(actions.length+1)*2^(width-1) := by
  induction actions generalizing tables records with
  | nil =>
    simp only [run,units,total_constant,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  | cons action rest ih =>
    have hs := step_mean hw hb tables records action hm hf.1 hf.2 hl.1
    let nextTables := fun raw => (step hw hb (seedAt width raw) (tables raw) action).value.1
    have hn : ∀ raw, raw<2^(width-1) → Model (hashKey hw hb (seedAt width raw)) (nextTables raw) (after records action) := by
      intro raw hr
      exact (step_correct hw hb (seedAt width raw) (tables raw) records action (hm raw hr)).1
    have ht := ih nextTables (after records action) hn (after_wellFormed records action hf) hl.2
    have he : (fun raw => units (run hw hb (seedAt width raw) (tables raw) (action::rest)))=
        (fun raw => units (step hw hb (seedAt width raw) (tables raw) action)+
          units (run hw hb (seedAt width raw) (nextTables raw) rest)+64) := by
      funext raw
      simp only [run,nextTables,units]
      omega
    rw [he,total_add,total_add,total_constant]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] at ht ⊢
    omega

def empty : Table := fun _ => []

theorem empty_model (hw : 0<width) (hb : bits≤width) (seed : Seed width) :
    Model (hashKey hw hb seed) empty [] := by intro b; rfl

theorem from_empty_mean (hw : 0<width) (hb : bits≤width) (actions : List (Action width))
    (hl : LoadSafe bits [] actions) :
    (∀ seed, Model (hashKey hw hb seed) (run hw hb seed empty actions).value (finalRecords [] actions)) ∧
    total (2^(width-1)) (fun raw => units (run hw hb (seedAt width raw) empty actions)) ≤
      8192*(actions.length+1)*2^(width-1) := by
  have hf : WellFormed width [] := ⟨List.nodup_nil,by intro entry he; cases he⟩
  exact ⟨fun seed => (run_correct hw hb seed empty [] actions (empty_model hw hb seed) hf).1,
    run_mean hw hb (fun _ => empty) [] actions (fun raw _ => empty_model hw hb (seedAt width raw)) hf hl⟩

def clearFrom : Table → Nat → Nat → Result Table
  | table,_,0 => ⟨table,64,0⟩
  | table,start,count+1 =>
    let tail := clearFrom (write table start []) (start+1) count
    ⟨tail.value,tail.words+64,tail.requests⟩

theorem clear_frame (table : Table) (start count b : Nat) (hb : b<start ∨ start+count≤b) :
    (clearFrom table start count).value b=table b := by
  induction count generalizing table start with
  | zero => rfl
  | succ count ih =>
    have hn : b≠start := by omega
    have ht := ih (write table start []) (start+1) (by omega)
    simpa only [clearFrom,write,ite_eq_right hn] using ht

theorem clear_correct (table : Table) (start count b : Nat) (hlo : start≤b) (hhi : b<start+count) :
    (clearFrom table start count).value b=[] := by
  induction count generalizing table start with
  | zero => omega
  | succ count ih =>
    by_cases he : b=start
    · subst b
      have ht := clear_frame (write table start []) (start+1) count start (Or.inl (by omega))
      simpa only [clearFrom,write,ite_true] using ht
    · exact ih (write table start []) (start+1) (by omega) (by omega)

theorem clear_bound (table : Table) (start count : Nat) : units (clearFrom table start count) ≤ 128*(count+1) := by
  induction count generalizing table start with
  | zero => exact (by change 64 ≤ 128; decide)
  | succ count ih =>
    have ht := ih (write table start []) (start+1)
    simp only [clearFrom,units]; simp only [units] at ht; omega

def create (bits : Nat) (fresh : Table) : Result Table :=
  let cleared := clearFrom fresh 0 (2^bits)
  ⟨fun b => if b<2^bits then cleared.value b else [],cleared.words+64,cleared.requests⟩

theorem create_model (bits : Nat) (fresh : Table) (index : Nat → Nat) : Model index (create bits fresh).value [] := by
  intro b
  by_cases hb : b<2^bits
  · simpa only [create,ite_eq_left hb,List.filter_nil] using clear_correct fresh 0 (2^bits) b (Nat.zero_le _) (by omega)
  · simp only [create,ite_eq_right hb,List.filter_nil]

theorem create_bound (bits : Nat) (fresh : Table) : units (create bits fresh) ≤ 256*(2^bits+1) := by
  have h := clear_bound fresh 0 (2^bits)
  have hp : 0 < 2^bits := Nat.two_pow_pos bits
  simp only [create,units]; simp only [units] at h; omega

def initializeAndRun (hw : 0<width) (hb : bits≤width) (seed : Seed width) (fresh : Table)
    (actions : List (Action width)) : Result Table :=
  let created := create bits fresh
  let out := run hw hb seed created.value actions
  ⟨out.value,created.words+out.words+64,created.requests+out.requests⟩

theorem initialized_correct_mean (hw : 0<width) (hb : bits≤width) (fresh : Table) (actions : List (Action width))
    (hl : LoadSafe bits [] actions) :
    (∀ seed, Model (hashKey hw hb seed) (initializeAndRun hw hb seed fresh actions).value (finalRecords [] actions)) ∧
    total (2^(width-1)) (fun raw => units (initializeAndRun hw hb (seedAt width raw) fresh actions)) ≤
      16384*(2^bits+actions.length+1)*2^(width-1) := by
  have hf : WellFormed width [] := ⟨List.nodup_nil,by intro entry he; cases he⟩
  have hr := run_mean hw hb (fun _ => (create bits fresh).value) [] actions
    (fun raw _ => create_model bits fresh (hashKey hw hb (seedAt width raw))) hf hl
  refine ⟨fun seed => (run_correct hw hb seed (create bits fresh).value [] actions
    (create_model bits fresh (hashKey hw hb seed)) hf).1,?_⟩
  have hi := Nat.mul_le_mul_right (2^(width-1)) (create_bound bits fresh)
  have he : (fun raw => units (initializeAndRun hw hb (seedAt width raw) fresh actions))=
      (fun raw => units (create bits fresh)+units (run hw hb (seedAt width raw) (create bits fresh).value actions)+64) := by
    funext raw
    simp only [initializeAndRun,units]; omega
  rw [he,total_add,total_add]
  simp only [total_constant]
  rw [Nat.mul_comm (2^(width-1)) (units (create bits fresh))]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at hi hr ⊢
  omega

end DynamicLexBFS.PaperHashHistory
