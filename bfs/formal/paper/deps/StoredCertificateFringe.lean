module
public import StoredCertificateWalk
public import FringeProgram

@[expose] public section

/-! The existing stored-access reconstruction executes against persistent
certificate fields. This proves its exact target grouping and charge;
the live-leaf map and ordered cut-fringe interpretation are separate
interfaces still to be joined to the full maintained update. -/
namespace DynamicLexBFS.StoredCertificateFringe
open CertificateHeap CertificateRecord CertificateFootprint StoredCertificateWalk
variable {α : Type}

def labels (F : MemoWalk.Forest) (input : List (α × Nat)) : List (α × Nat) :=
  List.zip (input.map Prod.fst) ((input.map Prod.snd).map (MemoWalk.target F))

theorem labels_length (F : MemoWalk.Forest) (input : List (α × Nat)) :
    (labels F input).length = input.length := by
  simp [labels]

theorem reconstruct_groups (state : State α) (shape : Shape α) (cells : Nat → List α)
    (T : Nat) (hv : Valid state shape) (he : Exact state shape) (input : List (α × Nat)) :
    (FringeProgram.reconstruct (forest state shape T hv he) input).cells =
      FringeGrouping.groups (labels (forest state shape T hv he) input) := by
  have hb := (FringeProgram.batch_refines (forest state shape T hv he)
    (input.map Prod.snd) (fun _ => none)).1
  have hw := (walk_bound state shape cells T hv he (input.map Prod.snd)).1
  simp only [FringeProgram.reconstruct,hb,hw]
  rw [(FringeProgram.accumulate_refines _ _).1]
  rfl

theorem reconstruct_charge (state : State α) (shape : Shape α) (cells : Nat → List α)
    (T : Nat) (hv : Valid state shape) (he : Exact state shape) (input : List (α × Nat)) :
    (FringeProgram.reconstruct (forest state shape T hv he) input).charge ≤
      16 * input.length + 8 * EventCharge.laterEvents T (interpret cells shape) := by
  let F := forest state shape T hv he
  have hb := FringeProgram.batch_refines F (input.map Prod.snd) (fun _ => none)
  have hw := walk_bound state shape cells T hv he (input.map Prod.snd)
  have hg := FringeGrouping.grouping_cost_bound (labels F input)
  rw [labels_length] at hg
  have hc := reconstruct_groups state shape cells T hv he input
  change (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).cost +
    (FringeProgram.accumulate (List.zip (input.map Prod.fst)
      (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers) FringeGrouping.empty).cost +
    2 * (FringeProgram.reconstruct F input).cells.length +
    ((FringeProgram.reconstruct F input).cells.map (fun c => c.2.length)).sum + 3 * input.length ≤ _
  rw [hb.1,hw.1,(FringeProgram.accumulate_refines _ _).2,hc]
  change (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).cost +
    FringeGrouping.additionCost (labels F input) FringeGrouping.empty +
    2 * (FringeGrouping.groups (labels F input)).length +
    ((FringeGrouping.groups (labels F input)).map (fun c => c.2.length)).sum + 3 * input.length ≤ _
  have hwalk := hw.2
  simp only [List.length_map] at hwalk
  change (MemoWalk.batch F (input.map Prod.snd) (fun _ => none)).visits ≤
    input.length + 2 * EventCharge.laterEvents T (interpret cells shape) at hwalk
  unfold FringeGrouping.groupingCost at hg
  omega

end DynamicLexBFS.StoredCertificateFringe
