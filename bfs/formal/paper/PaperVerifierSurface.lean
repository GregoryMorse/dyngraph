module
public import PaperVerifierCandidate
public import PaperVerifierRecovery
public import CandidateBounds
public import PaperProjection

@[expose] public section

/-! LEX:prop:verify: compose all work surrounding canonical recording.
The canonical record builder is deliberately NOT charged by these meters.
Its shared static replay dependency stays in S03; no selected counter or
caller-supplied total-cost contract fills that gap. -/
namespace DynamicLexBFS.PaperVerifierSurface
open History Completion PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def recordedWeight : Option (Tree α) → Nat
  | none => 0
  | some h => TreeCompare.weight h

def compareRecorded (built : Option (Tree α)) (candidate : Tree α) : Result Bool :=
  match built with
  | none => ⟨false,64,0⟩
  | some actual =>
      let compared := PaperVerifierCompare.compare actual candidate
      ⟨compared.value,compared.words+64,compared.requests⟩

theorem recorded_refines (built : Option (Tree α)) (candidate : Tree α) :
    (compareRecorded built candidate).value=(match built with
      | none => false
      | some actual => (TreeCompare.compare actual candidate).1) ∧
      units (compareRecorded built candidate) ≤ 512*(recordedWeight built+TreeCompare.weight candidate)+64 := by
  cases built with
  | none => exact ⟨rfl,by simp only [compareRecorded,units,recordedWeight]; omega⟩
  | some actual =>
    have hc := PaperVerifierCompare.compare_refines actual candidate
    refine ⟨hc.1,?_⟩
    simp only [compareRecorded,units,recordedWeight]
    simp only [units] at hc
    omega

def finish (built : Option (Tree α)) (V order : List α) (C : CandidateCertificate.Input α) : Result Bool :=
  let converted := PaperVerifierCandidate.convert C.tree
  let recorded := compareRecorded built converted.value
  let cached := PaperVerifierCandidate.validate V order C.tree C.leaf C.rest C.residue
  ⟨recorded.value && cached.value,converted.words+recorded.words+cached.words+64,
    converted.requests+recorded.requests+cached.requests⟩

theorem finish_refines (built : Option (Tree α)) (V order : List α) (C : CandidateCertificate.Input α) :
    (finish built V order C).value=((match built with
      | none => false
      | some actual => (TreeCompare.compare actual (CandidateTree.forget C.tree)).1) &&
        (CandidateCaches.check V order C.tree C.leaf C.rest C.residue).1) ∧
      units (finish built V order C) ≤ 16384*(TreeCompare.weight (CandidateTree.forget C.tree)+
        recordedWeight built+V.length+order.length+C.leaf.length+C.rest.length+C.residue.length+1) := by
  have hc := PaperVerifierCandidate.convert_refines C.tree
  have hm := recorded_refines built (CandidateTree.forget C.tree)
  have hv := PaperVerifierCandidate.validate_refines V order C.tree C.leaf C.rest C.residue
  refine ⟨?_,?_⟩
  · simp only [finish,hc.1,hm.1,hv.1]
  · simp only [finish,hc.1,units]
    simp only [units] at hc hm hv
    omega

theorem same_acceptance (succ : α → List α) (r : α) (V order : List α)
    (C : CandidateCertificate.Input α) :
    (finish (NamedVerifier.record succ r V order).1 V order C).value=
      (CandidateCertificate.check succ r V order C).1 := by
  rw [(finish_refines (NamedVerifier.record succ r V order).1 V order C).1]
  simp only [CandidateCertificate.check,CandidateForget.run_correct,NamedVerifier.check]
  cases he : (NamedVerifier.record succ r V order).1 <;> rfl

theorem acceptance_and_surrounding_budget (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : CandidateCertificate.Input α) (K : Nat)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hw : TreeCompare.weight (CandidateTree.forget C.tree) ≤ K*(V.length+Size.arcs E V+1))
    (hm : C.leaf.length+C.rest.length+C.residue.length ≤ K*(V.length+Size.arcs E V+1)) :
    ((finish (NamedVerifier.record succ r V order).1 V order C).value=true ↔
      Equiv (CandidateTree.forget C.tree) (run E 1 order (Size.initial r V)) ∧
        CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue) ∧
      units (finish (NamedVerifier.record succ r V order).1 V order C) ≤
        65536*(K+2)*(V.length+Size.arcs E V+1) := by
  obtain ⟨actual,hbuilt,_,hweight,_⟩ := NamedVerifier.record_correct_cost E succ r V order hr hn hc ho ha hs
  have hf := (finish_refines (NamedVerifier.record succ r V order).1 V order C).2
  have hlen := CandidateBounds.order_length E r V order hr hn ho
  have hsum : TreeCompare.weight (CandidateTree.forget C.tree)+
      recordedWeight (NamedVerifier.record succ r V order).1+V.length+order.length+
      C.leaf.length+C.rest.length+C.residue.length+1 ≤ (2*K+6)*(V.length+Size.arcs E V+1) := by
    rw [hbuilt,recordedWeight]
    calc
      _ ≤ 2*(K*(V.length+Size.arcs E V+1))+6*(V.length+Size.arcs E V+1) := by omega
      _ = (2*K+6)*(V.length+Size.arcs E V+1) := by simp only [Nat.add_mul,Nat.mul_assoc]
  refine ⟨?_,?_⟩
  · rw [same_acceptance]
    exact (CandidateCertificate.check_correct_cost E succ r V order C hr hn hc ho ha hs).1
  · calc
      _ ≤ 16384*(TreeCompare.weight (CandidateTree.forget C.tree)+
          recordedWeight (NamedVerifier.record succ r V order).1+V.length+order.length+
          C.leaf.length+C.rest.length+C.residue.length+1) := hf
      _ ≤ 16384*((2*K+6)*(V.length+Size.arcs E V+1)) := Nat.mul_le_mul_left _ hsum
      _ = (16384*(2*K+6))*(V.length+Size.arcs E V+1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (65536*(K+2))*(V.length+Size.arcs E V+1) := Nat.mul_le_mul_right _ (by omega)

theorem checked_recoveries (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : CandidateCertificate.Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (finish (NamedVerifier.record succ r V order).1 V order C).value=true) :
    ((PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).value=order ∧
      units (PaperVerifierRecovery.recover (CandidateTree.forget C.tree)) ≤
        512*Size.nodes (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).requests=0) ∧
    (∀ T, IndexedSplit.Cellwise (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).value
      (fringe (run E 1 (order.take T) (Size.initial r V))) ∧
      units (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)) ≤
        2048*TreeCompare.weight (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).requests=0) ∧
    (ProjectionCost.Represents E r order (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).forest ∧
      (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).words ≤
        384*Size.nodes (CandidateTree.forget C.tree)) := by
  have hcheck : (CandidateCertificate.check succ r V order C).1=true := by
    rw [← same_acceptance]
    exact hy
  have he := ((CandidateCertificate.check_correct_cost E succ r V order C hr hn hc ho ha hs).1.mp hcheck).1
  have hf := PaperVerifierRecovery.recorded_recoveries E r V order (CandidateTree.forget C.tree) hr hn ho he
  refine ⟨⟨hf.1.1,hf.1.2,PaperVerifierRecovery.recover_requests _⟩,?_,
    PaperProjection.projection_correct_words E r V order (CandidateTree.forget C.tree) hr hn hc ho he⟩
  intro T
  exact ⟨(hf.2 T).1,(hf.2 T).2,PaperVerifierRecovery.query_requests _ _⟩

end DynamicLexBFS.PaperVerifierSurface
