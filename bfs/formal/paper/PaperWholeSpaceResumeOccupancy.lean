module
public import PaperWholeSpaceEntryOccupancy
public import PaperWholeSpaceStoredFinishMean

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:complexity:certificate_space. The resumed search starts from a
proved replay prefix. Count that actual resident state using its live
certificate, instead of carrying every card charged by the preceding cut. -/
namespace DynamicLexBFS.PaperWholeSpaceResumeOccupancy
open History Completion CertificateHeap PaperBankProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

theorem prefix_banks {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V seen : List Nat)
    (history : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (live : List Nat)
    (ready : Ready E r V seen history) (logical : LeafMachine.Model state seen history)
    (replay : Equiv history (History.run E 1 seen (Size.initial r V)))
    (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V) (hg : PaperGraphIndex.Model E graph)
    (rep : StoredRep bits records state graph live)
    (inventory : CertificateInventory bits V records state)
    (only : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (empty : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (doneKeys : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (records .incoming))
    (wf : ∀ bank, PaperHashHistory.WellFormed width (records bank)) :
    ∀ bank, (records bank).length≤27*PaperTimeClausesModel.graphSize E V+38 := by
  obtain ⟨cells,order,shape,base,interpreted,done⟩ := logical.2
  have hist := interpreted.trans replay
  have nodes := CertificateFootprint.recorded_storage_bound state.base.certificate shape cells E r V seen
    base.certificate base.footprint hist root unique ready.unique ready.subset
  have count := PaperWholeSpaceEntry.certificate_length bits V records state inventory only empty
  have registered : History.vertices (interpret cells shape) ⊆ V :=
    (hist.vertices.trans ((History.run_vertices E 1 seen (Size.initial r V)).trans
      (Size.initial_vertices r V root))).subset
  have completed := PaperWholeSpaceDoneInventory.bank_bound bits V (records .done) state.done cells shape
    rep.word.done done registered (wf .done) doneKeys
  have rows := PaperWholeSpaceGraphInventory.graph_bank_bounds bits V (records .outgoing) (records .incoming) graph E
    rep.word.outgoing rep.word.incoming hg support outKeys inKeys (wf .outgoing) (wf .incoming)
  intro bank
  cases bank with
  | certificate =>
    change (records .certificate).length≤27*(V.length+Size.arcs E V)+38
    omega
  | done =>
    change (records .done).length≤27*(V.length+Size.arcs E V)+38
    omega
  | outgoing =>
    change (records .outgoing).length≤27*(V.length+Size.arcs E V)+38
    have bound := rows.1
    omega
  | incoming =>
    change (records .incoming).length≤27*(V.length+Size.arcs E V)+38
    have bound := rows.2
    omega

theorem bank_peak_at_graph_size (E : Nat → Nat → Bool) (V seen : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (unique : V.Nodup) (records : Records)
    (occupied : ∀ bank, (records bank).length≤27*PaperTimeClausesModel.graphSize E V+38)
    (point : Nat)
    (counted : point≤148*(max (max (records .certificate).length (records .done).length)
      (max (records .outgoing).length (records .incoming).length)+1152*PaperStoredSearchMean.envelope graph V seen+1)) :
    point≤345000*(PaperTimeClausesModel.graphSize E V+1) := by
  let G := PaperTimeClausesModel.graphSize E V
  have bank : max (max (records .certificate).length (records .done).length)
      (max (records .outgoing).length (records .incoming).length)≤27*G+38 :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨occupied .certificate,occupied .done⟩,
      Nat.max_le.mpr ⟨occupied .outgoing,occupied .incoming⟩⟩
  have work : PaperStoredSearchMean.envelope graph V seen≤2*G+1 := by
    have h := graph_envelope E V seen graph hg support unique
    change _≤2*(V.length+Size.arcs E V)+1
    omega
  change point≤345000*(G+1)
  omega

end DynamicLexBFS.PaperWholeSpaceResumeOccupancy
