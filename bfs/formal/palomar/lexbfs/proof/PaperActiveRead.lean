module
public import PaperOuterModel

@[expose] public section

/-! Actual order/partition cursor reads and tagged-payload filtering. The
remaining live rows, not an assumed residue group, are scanned and copied. -/
namespace DynamicLexBFS.PaperActiveRead
open PaperVerifierMeter
variable {α : Type}

def read {κ : Type} [DecidableEq κ] (next : κ → κ) (stop : κ) : Nat → κ → Result (List κ)
  | 0,_ => ⟨[],64,0⟩
  | fuel+1,start =>
    let found := next start
    if found=stop then ⟨[],64,1⟩ else
      let tail := read next stop fuel found
      ⟨found::tail.value,tail.words+64,tail.requests+1⟩

theorem read_refines {κ : Type} [DecidableEq κ] (next : κ → κ) (stop : κ) (fuel : Nat) (start : κ) :
    (read next stop fuel start).value=(LinkedRead.read next stop fuel start).1 ∧
    units (read next stop fuel start) ≤ 128*(LinkedRead.read next stop fuel start).2+64 ∧
    (LinkedRead.read next stop fuel start).1.length ≤ (LinkedRead.read next stop fuel start).2 := by
  induction fuel generalizing start with
  | zero => exact ⟨rfl,by change 64 ≤ 64; decide,Nat.le_refl 0⟩
  | succ fuel ih =>
    by_cases he : next start=stop
    · exact ⟨by simp only [read,LinkedRead.read,ite_eq_left he],
        by simp only [read,LinkedRead.read,ite_eq_left he,units]; omega,
        by simp only [LinkedRead.read,ite_eq_left he,List.length_nil]; omega⟩
    · have ht := ih (next start)
      refine ⟨by simp only [read,LinkedRead.read,ite_eq_right he,ht.1],?_,?_⟩
      · simp only [read,LinkedRead.read,ite_eq_right he,units]
        simp only [units] at ht
        omega
      · simp only [LinkedRead.read,ite_eq_right he,List.length_cons]
        omega

def options : List (Option α) → Result (List α)
  | [] => ⟨[],64,0⟩
  | v::vs =>
    let tail := options vs
    ⟨match v with | none => tail.value | some a => a::tail.value,tail.words+64,tail.requests⟩

theorem options_refines (xs : List (Option α)) :
    (options xs).value=xs.filterMap id ∧ units (options xs) ≤ 128*xs.length+64 := by
  induction xs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    cases v <;> refine ⟨by simp only [options,List.filterMap_cons,ih.1,id_eq],?_⟩ <;>
      simp only [options,units,List.length_cons] <;> simp only [units] at ih <;> omega

def members : List (Sum Nat α) → Result (List α)
  | [] => ⟨[],64,0⟩
  | v::vs =>
    let tail := members vs
    ⟨match v with | .inl _ => tail.value | .inr a => a::tail.value,tail.words+64,tail.requests⟩

theorem members_refines (xs : List (Sum Nat α)) :
    (members xs).value=xs.filterMap PartitionRead.decode ∧ units (members xs) ≤ 128*xs.length+64 := by
  induction xs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    cases v <;> refine ⟨by simp only [members,List.filterMap_cons,ih.1,PartitionRead.decode],?_⟩ <;>
      simp only [members,units,List.length_cons] <;> simp only [units] at ih <;> omega

variable [DecidableEq α]

def cell (state : IndexedCells.State α) (c fuel : Nat) : Result (List α) :=
  let found := read state.links.next (IndexedCells.sentinel c) fuel (IndexedCells.sentinel c)
  let out := members found.value
  ⟨out.value,found.words+out.words+64,found.requests+out.requests⟩

theorem cell_refines (state : IndexedCells.State α) (c fuel : Nat) :
    (cell state c fuel).value=(PartitionRead.cell state c fuel).1 ∧
    units (cell state c fuel) ≤ 512*((PartitionRead.cell state c fuel).2+1) := by
  have hr := read_refines state.links.next (IndexedCells.sentinel c) fuel (IndexedCells.sentinel c)
  have hm := members_refines (LinkedRead.read state.links.next (IndexedCells.sentinel c) fuel (IndexedCells.sentinel c)).1
  refine ⟨by simp only [cell,hr.1,hm.1,PartitionRead.cell],?_⟩
  simp only [cell,hr.1,PartitionRead.cell,units]
  simp only [units] at hr hm
  omega

def rows (state : IndexedCells.State α) (fuel : Nat) : List Nat → Result (List (List α))
  | [] => ⟨[],64,0⟩
  | c::cs =>
    let first := cell state c fuel
    let tail := rows state fuel cs
    ⟨first.value::tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem rows_refines (state : IndexedCells.State α) (fuel : Nat) (cs : List Nat) :
    (rows state fuel cs).value=(PartitionRead.rows state fuel cs).1 ∧
    units (rows state fuel cs) ≤ 1024*(PartitionRead.rows state fuel cs).2+64 := by
  induction cs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons c cs ih =>
    have hf := cell_refines state c fuel
    refine ⟨by simp only [rows,hf.1,ih.1,PartitionRead.rows],?_⟩
    simp only [rows,PartitionRead.rows,units]
    simp only [units] at hf ih
    omega

def partition (state : IndexedRefinement.State α) (fuel : Nat) : Result (List (List α)) :=
  let slots := read state.outer.next 0 fuel 0
  let found := rows state.members fuel slots.value
  ⟨found.value,slots.words+found.words+64,slots.requests+found.requests⟩

theorem partition_refines (state : IndexedRefinement.State α) (fuel : Nat) :
    (partition state fuel).value=(PartitionRead.read state fuel).1 ∧
    units (partition state fuel) ≤ 2048*((PartitionRead.read state fuel).2+1) := by
  have hs := read_refines state.outer.next 0 fuel 0
  have hr := rows_refines state.members fuel (LinkedRead.read state.outer.next 0 fuel 0).1
  refine ⟨by simp only [partition,hs.1,hr.1,PartitionRead.read],?_⟩
  simp only [partition,hs.1,PartitionRead.read,units]
  simp only [units] at hs hr
  omega

def flattenRows : List (List α) → Result (List α)
  | [] => ⟨[],64,0⟩
  | C::Q =>
    let tail := flattenRows Q
    let joined := PaperBoundaryRows.append C tail.value
    ⟨joined.value,tail.words+joined.words+64,tail.requests+joined.requests⟩

omit [DecidableEq α] in
theorem flatten_refines (Q : List (List α)) :
    (flattenRows Q).value=(PartitionRead.flattenRows Q).1 ∧
    units (flattenRows Q) ≤ 512*(PartitionRead.flattenRows Q).2+64 := by
  induction Q with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons C Q ih =>
    have ha := PaperBoundaryRows.append_refines C (PartitionRead.flattenRows Q).1
    refine ⟨by simp only [flattenRows,ih.1,ha.1,PartitionRead.flattenRows],?_⟩
    simp only [flattenRows,ih.1,PartitionRead.flattenRows,units]
    simp only [units] at ih ha
    omega

def residue (state : IndexedRefinement.State α) (fuel : Nat) : Result (List α) :=
  let found := partition state fuel
  let joined := flattenRows found.value
  ⟨joined.value,found.words+joined.words+64,found.requests+joined.requests⟩

theorem residue_refines (state : IndexedRefinement.State α) (fuel : Nat) :
    (residue state fuel).value=(PartitionRead.residue state fuel).1 ∧
    units (residue state fuel) ≤ 4096*((PartitionRead.residue state fuel).2+1) := by
  have hp := partition_refines state fuel
  have hf := flatten_refines (PartitionRead.read state fuel).1
  refine ⟨by simp only [residue,hp.1,hf.1,PartitionRead.residue],?_⟩
  simp only [residue,hp.1,PartitionRead.residue,units]
  simp only [units] at hp hf
  omega

end DynamicLexBFS.PaperActiveRead
