module
public import PaperWholeSpaceEntryInvariant
public import PaperWholeSpaceBankBound
public import PaperWholeSpaceCertificateKeys

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Convert the certificate
inventory's filtered count into an actual bank-length bound when the
executed client has proved key coverage. Adjacent banks are counted
from their own interpreted rows and the output certificate. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open History Completion CertificateHeap PaperBankProgram PaperHashBuckets
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceGraphInventory

theorem certificate_length (bits : Nat) (V : List Nat) (records : Records) (state : LeafMachine.State Nat)
    (inventory : CertificateInventory bits V records state)
    (only : OnlyCertificate bits (records .certificate))
    (empty : PaperWholeSpaceScratch.Empty bits (records .certificate)) :
    (records .certificate).length ≤ 12 * (CertificateFootprint.allocated state.base.certificate).length + 3*V.length + 2 := by
  have counted : ∀ q ∈ (records .certificate).map Prod.fst, ResidentKey bits q := by
    intro q present
    rcases only q present with live | (⟨v,bound,rfl⟩ | ⟨v,bound,rfl⟩)
    · exact live
    · exact False.elim (((PaperRowLookup.none_iff _ _).mp (empty.1 v bound)) present)
    · exact False.elim (((PaperRowLookup.none_iff _ _).mp (empty.2 v bound)) present)
  let pick := fun q => @decide (ResidentKey bits q) (Classical.propDecidable _)
  have all : ((records .certificate).map Prod.fst).filter pick = (records .certificate).map Prod.fst := by
    apply List.filter_eq_self.mpr
    intro q present
    exact @decide_eq_true _ (Classical.propDecidable _) (counted q present)
  have bound : (((records .certificate).map Prod.fst).filter pick).length ≤ _ := inventory.2
  rw [all,List.length_map] at bound
  exact bound

theorem occupied_banks {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (positions : List Entry) (bounds : Nat → Option Nat)
    (inv : Invariant bits E r V order state records positions bounds)
    (only : OnlyCertificate bits (records .certificate))
    (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V)
    (wf : ∀ bank, PaperHashHistory.WellFormed width (records bank)) :
    ∀ bank, (records bank).length ≤ 27*PaperTimeClausesModel.graphSize E V+38 := by
  let core := state.bfs.base.base.base.core
  obtain ⟨_,stored⟩ := inv.stored
  have model := inv.logical.2.1.core.core.core.core
  have nodes := PaperCertificatePeakBound.model_bound E r V order core model root unique
    (PaperGraphSupport.support_closed E V support)
  have cert := certificate_length bits V records core.machine inv.inventory only inv.scratch
  obtain ⟨cells,slots,shape,valid,replay,doneRep⟩ := model.machine.2
  have registered : History.vertices (interpret cells shape) ⊆ V :=
    (replay.vertices.trans ((run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V root))).subset
  have done := PaperWholeSpaceDoneInventory.bank_bound bits V (records .done) core.machine.done cells shape
    stored.word.done doneRep registered (wf .done) inv.doneKeys
  have graph := graph_bank_bounds bits V (records .outgoing) (records .incoming) state.graph E
    stored.word.outgoing stored.word.incoming inv.logical.1 support inv.outgoingKeys inv.incomingKeys (wf .outgoing) (wf .incoming)
  have arith : PaperTimeClausesModel.graphSize E V=V.length+Size.arcs E V := rfl
  intro bank
  cases bank
  · change (records .certificate).length ≤ _
    rw [arith] at nodes ⊢
    omega
  · change (records .done).length ≤ _
    rw [arith]
    omega
  · change (records .outgoing).length ≤ _
    rw [arith]
    have h := graph.1
    omega
  · change (records .incoming).length ≤ _
    rw [arith]
    have h := graph.2
    omega

end DynamicLexBFS.PaperWholeSpaceEntry
