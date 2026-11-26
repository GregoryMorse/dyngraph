module
public import PaperBoundarySurgery
public import PaperBoundaryLocate

@[expose] public section

/-! S03.cost: compose actual discovery, surgery, ordered row splicing and
named seeding. Seeding's row/member work is derived from the actual insert
loop even on invalid stores, not assumed from a desired partition. -/
namespace DynamicLexBFS.PaperBoundaryRebuild
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def assemble (state : CollapseView.State α) (rows : List (Nat × List α))
    (ins : Bool) (pivot y : α) (time : Nat) : Result (CollapseView.State α × List (Nat × List α)) :=
  let found := PaperBoundaryLocate.locate state rows pivot y time
  match found.value with
  | none => ⟨(state,rows),found.words+64,found.requests⟩
  | some (handle,event) =>
    let slots := PaperBoundaryLocate.slots state handle
    let changed := PaperBoundarySurgery.surgery state handle ins pivot y time event
    let spliced := PaperBoundarySplice.replace slots.value changed.value.2 rows
    ⟨(changed.value.1,spliced.value),found.words+slots.words+changed.words+spliced.words+64,
      found.requests+slots.requests+changed.requests+spliced.requests⟩

theorem assemble_refines (state : CollapseView.State α) (rows : List (Nat × List α))
    (ins : Bool) (pivot y : α) (time : Nat) :
    (assemble state rows ins pivot y time).value=
      ((BoundaryAssemble.assemble state rows ins pivot y time).state,
       (BoundaryAssemble.assemble state rows ins pivot y time).rows) ∧
    units (assemble state rows ins pivot y time) ≤
      8192*((BoundaryAssemble.assemble state rows ins pivot y time).charge+1) := by
  have hf := PaperBoundaryLocate.locate_refines state rows pivot y time
  cases hv : (BoundaryLocate.locate state rows pivot y time).1 with
  | none =>
    refine ⟨by simp only [assemble,hf.1,hv,BoundaryAssemble.assemble],?_⟩
    simp only [assemble,hf.1,hv,BoundaryAssemble.assemble,units]
    simp only [units] at hf
    omega
  | some pair =>
    rcases pair with ⟨handle,event⟩
    have hs := PaperBoundaryLocate.slots_refines state handle
    have hc := PaperBoundarySurgery.surgery_refines state handle ins pivot y time event
    have hp := PaperBoundarySplice.replace_refines (BoundarySlots.read state handle).1
      (BoundaryLocal.surgery state handle ins pivot y time event).rows rows
    refine ⟨?_,?_⟩
    · simp only [assemble,hf.1,hv,hs.1,hc.1,hp.1,BoundaryAssemble.assemble]
    · simp only [assemble,hf.1,hv,hs.1,hc.1,BoundaryAssemble.assemble,units]
      simp only [units] at hf hs hc hp
      omega

theorem insert_positive (state : IndexedCells.State α) (v : α) (target : Nat) :
    1 ≤ (IndexedCells.insert state v target).2 := by
  cases ho : state.owner v <;> simp only [IndexedCells.insert,ho] <;> omega

theorem insertMany_covers (target : Nat) (C : List α) (state : IndexedCells.State α) :
    C.length ≤ (IndexedSeed.insertMany target C state).2 := by
  induction C generalizing state with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    have hf := insert_positive state v target
    have ht := ih (IndexedCells.insert state v target).1
    simp only [IndexedSeed.insertMany,List.length_cons]
    omega

theorem seed_covers (rows : List (Nat × List α)) (state : IndexedRefinement.State α) :
    rows.length+PaperRecordingStep.rowMass rows ≤ (NamedSeed.append rows state).2 := by
  induction rows generalizing state with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    rcases row with ⟨i,C⟩
    have hf : C.length ≤ (IndexedSeed.appendCell state i C).2 := by
      have h := insertMany_covers i C state.members
      simp only [IndexedSeed.appendCell]
      omega
    have ht := ih (IndexedSeed.appendCell state i C).1
    simp only [NamedSeed.append,PaperRecordingStep.rowMass,List.length_cons,List.map_cons,List.sum_cons]
    simp only [PaperRecordingStep.rowMass] at ht
    omega

theorem seed_normalizes (rows : List (Nat × List α)) (state : IndexedRefinement.State α) :
    units (PaperRecordingSeed.seedRows rows state) ≤ 1024*((NamedSeed.append rows state).2+1) := by
  have h := (PaperRecordingSeed.seedRows_refines rows state).2
  have hc := seed_covers rows state
  omega

def rebuild (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (rows : List (Nat × List α)) (ins : Bool) (pivot y : α) (time : Nat) :
    Result (CertificateMachine.State α × CertificateLeafMap.Map α) :=
  let built := assemble state rows ins pivot y time
  let seeded := PaperRecordingSeed.seedRows built.value.2 partition
  ⟨(CollapseView.join built.value.1 seeded.value,built.value.1.stores.done),
    built.words+seeded.words+64,built.requests+seeded.requests⟩

theorem rebuild_refines (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (rows : List (Nat × List α)) (ins : Bool) (pivot y : α) (time : Nat) :
    (rebuild state partition rows ins pivot y time).value=
      ((BoundarySeed.rebuild state partition rows ins pivot y time).state,
       (BoundarySeed.rebuild state partition rows ins pivot y time).done) ∧
    units (rebuild state partition rows ins pivot y time) ≤
      16384*((BoundarySeed.rebuild state partition rows ins pivot y time).charge+1) := by
  have ha := assemble_refines state rows ins pivot y time
  have hs := (PaperRecordingSeed.seedRows_refines
    (BoundaryAssemble.assemble state rows ins pivot y time).rows partition).1
  have hn := seed_normalizes (BoundaryAssemble.assemble state rows ins pivot y time).rows partition
  refine ⟨?_,?_⟩
  · simp only [rebuild,ha.1,hs,BoundarySeed.rebuild,BoundarySeed.seed]
  · simp only [rebuild,ha.1,BoundarySeed.rebuild,BoundarySeed.seed,units]
    simp only [units] at ha hn
    omega

end DynamicLexBFS.PaperBoundaryRebuild
