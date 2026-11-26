module
public import CandidateCaches
public import CandidateForget

@[expose] public section

/-! Complete supplied event-tree/maps/residue checking on F's valid-order
domain. IDs are the candidate's own positive distinct handles. These
procedures count selected operations; physical hashing is not evaluated. -/
namespace DynamicLexBFS.CandidateCertificate
open CandidateTree History
variable {α : Type} [DecidableEq α]

structure Input (α : Type) where
  tree : View α
  leaf : List (α × Nat)
  rest : List (α × Option Nat)
  residue : List α

def check (succ : α → List α) (r : α) (V order : List α) (C : Input α) : Bool × Nat :=
  let converted := CandidateForget.run C.tree
  let recorded := NamedVerifier.check succ r V order converted.1
  let cached := CandidateCaches.check V order C.tree C.leaf C.rest C.residue
  (recorded.1 && cached.1,converted.2+recorded.2+cached.2+1)

theorem check_correct_cost (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup) :
    ((check succ r V order C).1=true ↔
      Equiv (forget C.tree) (History.run E 1 order (Size.initial r V)) ∧
      CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue) ∧
    (check succ r V order C).2 ≤
      80*Size.arcs E V+125*V.length+10*order.length+
      54*TreeCompare.weight (forget C.tree)+8*C.leaf.length+8*C.rest.length+
      4*C.residue.length+120 := by
  have ht := NamedVerifier.check_correct_cost E succ r V order (forget C.tree) hr hn hc ho ha hs
  have hm := CandidateCaches.check_charge V order C.tree C.leaf C.rest C.residue
  have hf := CandidateForget.run_charge C.tree
  constructor
  · simp only [check,CandidateForget.run_correct,Bool.and_eq_true,ht.1,CandidateCaches.check_correct]
  · change (CandidateForget.run C.tree).2+
      (NamedVerifier.check succ r V order (CandidateForget.run C.tree).1).2+
      (CandidateCaches.check V order C.tree C.leaf C.rest C.residue).2+1 ≤ _
    rw [CandidateForget.run_correct]
    omega

theorem checked_parts (succ : α → List α) (r : α) (V order : List α) (C : Input α)
    (hy : (check succ r V order C).1=true) :
    (NamedVerifier.check succ r V order (forget C.tree)).1=true ∧
      CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue := by
  have hbool : ((NamedVerifier.check succ r V order (forget C.tree)).1 &&
      (CandidateCaches.check V order C.tree C.leaf C.rest C.residue).1)=true := by
    simpa only [check,CandidateForget.run_correct] using hy
  simp only [Bool.and_eq_true] at hbool
  exact ⟨hbool.1,(CandidateCaches.check_correct V order C.tree C.leaf C.rest C.residue).mp hbool.2⟩

theorem checked_maps (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (check succ r V order C).1=true) :
    (RawMapCheck.build C.leaf).1=(CandidatePopulate.run CandidatePopulate.empty C.tree).1.leaf ∧
    (RawMapCheck.build C.rest).1=(CandidatePopulate.run CandidatePopulate.empty C.tree).1.rest ∧
    (C.leaf.map Prod.fst).Nodup ∧ (C.rest.map Prod.fst).Nodup ∧
    (CandidateCollect.residual C.tree).Perm C.residue := by
  have hp := checked_parts succ r V order C hy
  have hvertices : (vertices (forget C.tree)).Perm V := by
    simpa only [CandidateTree.location_vertices] using
      (CandidateTree.checked_locations E succ r V order C.tree hr hn hc ho ha hs hp.1).1
  have hleaf := (RawMapCheck.check_correct V
    (CandidatePopulate.run CandidatePopulate.empty C.tree).1.leaf C.leaf).mpr hp.2.2.1
  have hrest := (RawMapCheck.check_correct order
    (CandidatePopulate.run CandidatePopulate.empty C.tree).1.rest C.rest).mpr hp.2.2.2.1
  refine ⟨RawMapCheck.checked_ext V _ C.leaf ?_ hleaf,
    RawMapCheck.checked_ext order _ C.rest ?_ hrest,
    (RawMapCheck.checked_keys V _ C.leaf hn hleaf).1,
    (RawMapCheck.checked_keys order _ C.rest ho.2.1 hrest).1,hp.2.2.2.2⟩
  · intro v hv
    apply (CandidatePopulate.leaf_domain C.tree v).mpr
    exact fun hm => hv (hvertices.mem_iff.mp hm)
  · intro v hv
    exact (CandidateRest.checked_domain E succ r V order C.tree hr hn hc ho ha hs hp.1 v).mpr hv

theorem checked_recoveries (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (check succ r V order C).1=true) :
    ((VerifierOrder.recover (forget C.tree)).1=order ∧
      (VerifierOrder.recover (forget C.tree)).2 ≤ 5*Size.nodes (forget C.tree)+2) ∧
    (∀ T, IndexedSplit.Cellwise (FringeOutput.query T (forget C.tree)).1
      (fringe (History.run E 1 (order.take T) (Size.initial r V))) ∧
      (FringeOutput.query T (forget C.tree)).2 ≤ 12*TreeCompare.weight (forget C.tree)) ∧
    (ProjectionCost.Represents E r order (ProjectionProgram.project r (forget C.tree)) ∧
      ProjectionProgram.charge (ProjectionProgram.run r (forget C.tree)) ≤
        12*(V.length+Size.arcs E V)+20) :=
  (VerifierSuite.results E succ r V order (forget C.tree) hr hn hc ho ha hs).2.2
    (checked_parts succ r V order C hy).1

end DynamicLexBFS.CandidateCertificate
