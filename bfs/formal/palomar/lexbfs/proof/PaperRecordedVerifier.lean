module
public import PaperRecordingRecord
public import PaperVerifierSurface

@[expose] public section

/-! LEX:prop:verify, complete client-volume composition. Canonical recording
is now included in the same procedure. Dictionary-internal expected time is
still a separate mathematical obligation, not discharged by unit requests. -/
namespace DynamicLexBFS.PaperRecordedVerifier
open History Completion PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def check (succ : α → List α) (r : α) (V order : List α) (C : CandidateCertificate.Input α) : Result Bool :=
  let built := PaperRecordingRecord.record succ r V order
  let checked := PaperVerifierSurface.finish built.value V order C
  ⟨checked.value,built.words+checked.words+64,built.requests+checked.requests⟩

theorem same_acceptance (succ : α → List α) (r : α) (V order : List α) (C : CandidateCertificate.Input α) :
    (check succ r V order C).value=(CandidateCertificate.check succ r V order C).1 := by
  simp only [check,PaperRecordingRecord.record_refines,PaperVerifierSurface.same_acceptance]

theorem correct_client_bound (E : α → α → Bool) (succ : α → List α) (r : α)
    (V order : List α) (C : CandidateCertificate.Input α) (K : Nat)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hw : TreeCompare.weight (CandidateTree.forget C.tree) ≤ K*(V.length+Size.arcs E V+1))
    (hm : C.leaf.length+C.rest.length+C.residue.length ≤ K*(V.length+Size.arcs E V+1)) :
    ((check succ r V order C).value=true ↔
      Equiv (CandidateTree.forget C.tree) (run E 1 order (Size.initial r V)) ∧
        CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue) ∧
      units (check succ r V order C) ≤ 4194304*(K+1)*(V.length+Size.arcs E V+1) := by
  obtain ⟨_,_,_,_,hb⟩ := PaperRecordingRecord.record_correct_units E succ r V order hr hn hc ho ha hs
  have hf := (PaperVerifierSurface.acceptance_and_surrounding_budget E succ r V order C K hr hn hc ho ha hs hw hm).2
  have hconstant : 64 ≤ 64*(V.length+Size.arcs E V+1) := by omega
  refine ⟨?_,?_⟩
  · rw [same_acceptance]
    exact (CandidateCertificate.check_correct_cost E succ r V order C hr hn hc ho ha hs).1
  · have hsum : units (check succ r V order C) ≤
        2097152*(V.length+Size.arcs E V+1)+65536*(K+2)*(V.length+Size.arcs E V+1)+
          64*(V.length+Size.arcs E V+1) := by
      simp only [check,PaperRecordingRecord.record_refines,units]
      simp only [units] at hb hf
      omega
    calc
      _ ≤ 2097152*(V.length+Size.arcs E V+1)+65536*(K+2)*(V.length+Size.arcs E V+1)+
          64*(V.length+Size.arcs E V+1) := hsum
      _ = (2097152+65536*(K+2)+64)*(V.length+Size.arcs E V+1) := by simp only [Nat.add_mul]
      _ ≤ (4194304*(K+1))*(V.length+Size.arcs E V+1) := Nat.mul_le_mul_right _ (by omega)

theorem checked_recoveries (E : α → α → Bool) (succ : α → List α) (r : α)
    (V order : List α) (C : CandidateCertificate.Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (check succ r V order C).value=true) :
    ((PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).value=order ∧
      units (PaperVerifierRecovery.recover (CandidateTree.forget C.tree)) ≤ 512*Size.nodes (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).requests=0) ∧
    (∀ T, IndexedSplit.Cellwise (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).value
      (fringe (run E 1 (order.take T) (Size.initial r V))) ∧
      units (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)) ≤ 2048*TreeCompare.weight (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).requests=0) ∧
    (ProjectionCost.Represents E r order (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).forest ∧
      (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).words ≤ 384*Size.nodes (CandidateTree.forget C.tree)) := by
  have hf : (PaperVerifierSurface.finish (NamedVerifier.record succ r V order).1 V order C).value=true := by
    simpa only [check,PaperRecordingRecord.record_refines] using hy
  exact PaperVerifierSurface.checked_recoveries E succ r V order C hr hn hc ho ha hs hf

end DynamicLexBFS.PaperRecordedVerifier
