module
public import CandidateIds
public import CandidateRest

@[expose] public section

/-! Supplied leaf/rest entries and the residue are inputs to this
procedure, rather than correctness hypotheses on an invisible map. -/
namespace DynamicLexBFS.CandidateCaches
open CandidateTree RawMapCheck
variable {α : Type} [DecidableEq α]

def Valid (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) : Prop :=
  ((ids h).Nodup ∧ 0 ∉ ids h) ∧
  (V.Perm (leaf.map Prod.fst) ∧
    ∀ v ∈ V, (build leaf).1 v=(CandidatePopulate.run CandidatePopulate.empty h).1.leaf v) ∧
  (order.Perm (rest.map Prod.fst) ∧
    ∀ v ∈ order, (build rest).1 v=(CandidatePopulate.run CandidatePopulate.empty h).1.rest v) ∧
  (CandidateCollect.residual h).Perm residue

def check (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) : Bool × Nat :=
  let identity := CandidateIds.check h
  let expected := CandidatePopulate.run CandidatePopulate.empty h
  let leafCheck := RawMapCheck.check V expected.1.leaf leaf
  let restCheck := RawMapCheck.check order expected.1.rest rest
  let remaining := CandidateCollect.residualFrom h []
  let residueCheck := TreeBagCompare.checkBag residue remaining.1
  (identity.1 && leafCheck.1 && restCheck.1 && residueCheck.1,
    identity.2+expected.2+leafCheck.2+restCheck.2+remaining.2+residueCheck.2+4)

theorem check_correct (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) :
    (check V order h leaf rest residue).1=true ↔ Valid V order h leaf rest residue := by
  have hc : (CandidateCollect.residualFrom h []).1=CandidateCollect.residual h := by
    rw [CandidateCollect.residualFrom_correct,List.append_nil]
  simp only [check,Bool.and_eq_true,CandidateIds.check_correct,RawMapCheck.check_correct,
    hc,TreeBagCompare.checkBag_correct,Valid,and_assoc]

theorem check_charge (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) :
    (check V order h leaf rest residue).2 ≤
      40*TreeCompare.weight (forget h)+10*V.length+10*order.length+
      8*leaf.length+8*rest.length+4*residue.length+40 := by
  have hi := CandidateIds.check_charge h
  have hp := CandidatePopulate.run_charge CandidatePopulate.empty h
  have hl := RawMapCheck.check_charge V
    (CandidatePopulate.run CandidatePopulate.empty h).1.leaf leaf
  have hr := RawMapCheck.check_charge order
    (CandidatePopulate.run CandidatePopulate.empty h).1.rest rest
  have hc := CandidateCollect.residual_charge h
  have he : (CandidateCollect.residualFrom h []).1=CandidateCollect.residual h := by
    rw [CandidateCollect.residualFrom_correct,List.append_nil]
  have hb := TreeBagCompare.checkBag_charge residue (CandidateCollect.residualFrom h []).1
  rw [he] at hb
  have hm := CandidateCollect.residual_length h
  have hw := StoredSize.payload_bound (forget h)
  change (CandidateIds.check h).2+(CandidatePopulate.run CandidatePopulate.empty h).2+
    (RawMapCheck.check V (CandidatePopulate.run CandidatePopulate.empty h).1.leaf leaf).2+
    (RawMapCheck.check order (CandidatePopulate.run CandidatePopulate.empty h).1.rest rest).2+
    (CandidateCollect.residualFrom h []).2+
    (TreeBagCompare.checkBag residue (CandidateCollect.residualFrom h []).1).2+4 ≤ _
  rw [he]
  omega

end DynamicLexBFS.CandidateCaches
