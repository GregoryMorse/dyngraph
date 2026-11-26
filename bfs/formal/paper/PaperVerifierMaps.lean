module
public import PaperVerifierCompare

@[expose] public section

/-! The finite map-check clients cost every row/key traversal and actual
lookup/assignment. No abstract map equality, key scan or map construction is
assigned unit cost. Values are atomic handles/options in the paper use. -/
namespace DynamicLexBFS.PaperVerifierMaps
open PaperVerifierMeter
variable {α β : Type} [DecidableEq α]

def install (M : RawMapCheck.Index α β) : List (α × β) → Result (RawMapCheck.Index α β)
  | [] => ⟨M,64,0⟩
  | (v,b)::rows =>
      let tail := install (RawMapCheck.put M v b) rows
      ⟨tail.value,tail.words+64,tail.requests+1⟩

theorem install_refines (M : RawMapCheck.Index α β) (rows : List (α × β)) :
    (install M rows).value=(RawMapCheck.install M rows).1 ∧
      units (install M rows) ≤ 128*(rows.length+1) := by
  induction rows generalizing M with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons row rows ih =>
    rcases row with ⟨v,b⟩
    have ht := ih (RawMapCheck.put M v b)
    refine ⟨ht.1,?_⟩
    simp only [install,units,List.length_cons]
    simp only [units] at ht
    omega

def keys : List (α × β) → Result (List α)
  | [] => ⟨[],64,0⟩
  | row::rows =>
      let tail := keys rows
      ⟨row.1::tail.value,tail.words+64,tail.requests⟩

omit [DecidableEq α] in
theorem keys_refines (rows : List (α × β)) :
    (keys rows).value=rows.map Prod.fst ∧ units (keys rows) ≤ 128*(rows.length+1) := by
  induction rows with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons row rows ih =>
    refine ⟨?_,?_⟩
    · simp only [keys,ih.1,List.map_cons]
    · simp only [keys,units,List.length_cons] at *
      omega

def agrees [DecidableEq β] (expected observed : RawMapCheck.Index α β) : List α → Result Bool
  | [] => ⟨true,64,0⟩
  | v::vs =>
      if observed v=expected v then
        let tail := agrees expected observed vs
        ⟨tail.value,tail.words+64,tail.requests+2⟩
      else ⟨false,64,2⟩

omit [DecidableEq α] in
theorem agrees_refines [DecidableEq β] (expected observed : RawMapCheck.Index α β) (domain : List α) :
    (agrees expected observed domain).value=(RawMapCheck.agrees expected observed domain).1 ∧
      units (agrees expected observed domain) ≤ 128*(domain.length+1) := by
  induction domain with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons v vs ih =>
    by_cases he : observed v=expected v
    · refine ⟨?_,?_⟩
      · simp only [agrees,RawMapCheck.agrees,ite_eq_left he,ih.1]
      · simp only [agrees,ite_eq_left he,units,List.length_cons]
        simp only [units] at ih
        omega
    · simp only [agrees,RawMapCheck.agrees,ite_eq_right he,units,List.length_cons]
      exact ⟨True.intro,by omega⟩

def check [DecidableEq β] (domain : List α) (expected : RawMapCheck.Index α β)
    (rows : List (α × β)) : Result Bool :=
  let observed := install (fun _ => none) rows
  let projected := keys rows
  let bag := PaperVerifierCompare.bagCheck projected.value domain
  let values := agrees expected observed.value domain
  ⟨bag.value && values.value,observed.words+projected.words+bag.words+values.words+64,
    observed.requests+projected.requests+bag.requests+values.requests⟩

theorem check_refines [DecidableEq β] (domain : List α) (expected : RawMapCheck.Index α β)
    (rows : List (α × β)) :
    (check domain expected rows).value=(RawMapCheck.check domain expected rows).1 ∧
      units (check domain expected rows) ≤ 1024*(rows.length+domain.length+1) := by
  have hi := install_refines (fun _ => none) rows
  have hk := keys_refines rows
  have hb := PaperVerifierCompare.bag_refines (rows.map Prod.fst) domain
  have hv := agrees_refines expected (RawMapCheck.install (fun _ => none) rows).1 domain
  refine ⟨?_,?_⟩
  · simp only [check,hi.1,hk.1,RawMapCheck.build,hb.1,hv.1,RawMapCheck.check]
  · simp only [check,hi.1,hk.1,units]
    simp only [units,List.length_map] at hi hk hb hv
    omega

/-- Directly install a cell's members; no temporary pair-list or repeated
length scan is needed to construct the expected leaf index. -/
def installCell (M : RawMapCheck.Index α Nat) (i : Nat) : List α → Result (RawMapCheck.Index α Nat)
  | [] => ⟨M,64,0⟩
  | v::vs =>
      let tail := installCell (RawMapCheck.put M v i) i vs
      ⟨tail.value,tail.words+64,tail.requests+1⟩

theorem installCell_refines (M : RawMapCheck.Index α Nat) (i : Nat) (C : List α) :
    (installCell M i C).value=(RawMapCheck.install M (C.map (fun v => (v,i)))).1 ∧
      units (installCell M i C) ≤ 128*(C.length+1) := by
  induction C generalizing M with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons v vs ih =>
    have ht := ih (RawMapCheck.put M v i)
    refine ⟨?_,?_⟩
    · simp only [installCell,List.map_cons,RawMapCheck.install,ht.1]
    · simp only [installCell,units,List.length_cons]
      simp only [units] at ht
      omega

end DynamicLexBFS.PaperVerifierMaps
