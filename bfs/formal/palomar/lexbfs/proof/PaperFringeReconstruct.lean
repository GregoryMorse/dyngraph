module
public import PaperFringeWalk

@[expose] public section

/-! S03.cost: three real field/pair passes, memoized walk, and the already
costed stable grouping with all reversals. Universal normalization is proved
before any old certificate-specific event bound is used. -/
namespace DynamicLexBFS.PaperFringeReconstruct
open PaperVerifierMeter
variable {α : Type}

def first : List (α × Nat) → Result (List α)
  | [] => ⟨[],64,0⟩
  | z::zs => let out := first zs; ⟨z.1::out.value,out.words+64,out.requests⟩

theorem first_refines (xs : List (α × Nat)) :
    (first xs).value=xs.map Prod.fst ∧ units (first xs) ≤ 128*xs.length+64 := by
  induction xs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons z zs ih =>
    refine ⟨by simp only [first,ih.1,List.map_cons],?_⟩
    simp only [first,units,List.length_cons]
    simp only [units] at ih
    omega

def second : List (α × Nat) → Result (List Nat)
  | [] => ⟨[],64,0⟩
  | z::zs => let out := second zs; ⟨z.2::out.value,out.words+64,out.requests⟩

theorem second_refines (xs : List (α × Nat)) :
    (second xs).value=xs.map Prod.snd ∧ units (second xs) ≤ 128*xs.length+64 := by
  induction xs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons z zs ih =>
    refine ⟨by simp only [second,ih.1,List.map_cons],?_⟩
    simp only [second,units,List.length_cons]
    simp only [units] at ih
    omega

def pair : List α → List Nat → Result (List (α × Nat))
  | [],_ => ⟨[],64,0⟩
  | _::_,[] => ⟨[],64,0⟩
  | v::vs,x::xs => let out := pair vs xs; ⟨(v,x)::out.value,out.words+64,out.requests⟩

theorem pair_refines (vs : List α) (xs : List Nat) :
    (pair vs xs).value=List.zip vs xs ∧ units (pair vs xs) ≤ 128*vs.length+64 := by
  induction vs generalizing xs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    cases xs with
    | nil => exact ⟨rfl,by simp only [pair,units,List.length_cons]; omega⟩
    | cons x xs =>
      have ht := ih xs
      refine ⟨by simp only [pair,List.zip_cons_cons,ht.1],?_⟩
      simp only [pair,units,List.length_cons]
      simp only [units] at ht
      omega

def reconstruct (F : MemoWalk.Forest) (input : List (α × Nat)) : Result (List (Nat × List α)) :=
  let starts := second input
  let walked := PaperFringeWalk.batch F starts.value (fun _ => none)
  let vertices := first input
  let paired := pair vertices.value walked.value.1
  let grouped := PaperRecordingGroups.group paired.value
  ⟨grouped.value,starts.words+walked.words+vertices.words+paired.words+grouped.words+64,
    starts.requests+walked.requests+vertices.requests+paired.requests+grouped.requests⟩

theorem reconstruct_refines (F : MemoWalk.Forest) (input : List (α × Nat)) :
    (reconstruct F input).value=(FringeProgram.reconstruct F input).cells ∧
    units (reconstruct F input) ≤ 8192*((FringeProgram.reconstruct F input).charge+1) := by
  have hs := second_refines input
  have hw := PaperFringeWalk.batch_refines F (input.map Prod.snd) (fun _ => none)
  have hv := first_refines input
  have hp := pair_refines (input.map Prod.fst) (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers
  have hg := PaperRecordingGroups.group_refines
    (List.zip (input.map Prod.fst) (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers)
  have ha := (FringeProgram.accumulate_refines
    (List.zip (input.map Prod.fst) (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers)
    FringeGrouping.empty).1
  have hl : (List.zip (input.map Prod.fst)
      (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers).length ≤ input.length := by
    simp only [List.length_zip,List.length_map]
    exact Nat.min_le_left _ _
  refine ⟨?_,?_⟩
  · simp only [reconstruct,hs.1,hw.1,hv.1,hp.1,hg.1,FringeProgram.reconstruct,ha,FringeGrouping.groups]
  · simp only [reconstruct,hs.1,hw.1,hv.1,hp.1,FringeProgram.reconstruct,units]
    simp only [units,List.length_map] at hs hw hv hp hg
    omega

end DynamicLexBFS.PaperFringeReconstruct
