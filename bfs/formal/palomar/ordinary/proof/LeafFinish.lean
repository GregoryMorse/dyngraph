module
public import LeafCompletion
public import StoredFinish

@[expose] public section

/-! Complete prefix-to-output correctness for the continuation that also
maintains completed-vertex leaf indices. The node bound is about its actual
resulting store and the charge is about this same execution. -/
namespace DynamicLexBFS.LeafFinish
open History Completion CertificateHeap LeafMachine IndexedCost
variable {α : Type} [DecidableEq α]

theorem complete_prefix_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V pre : List α) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V))
    (he : Equiv h (run E 1 pre (Size.initial r V))) (hm : Model state pre h) :
    let out := LeafCompletion.finish succ pred r V.length (1+pre.length) state
    RootedOrder E r V (pre ++ out.suffix) ∧
    Terminal E r (pre ++ out.suffix) (run E (1+pre.length) out.suffix h) ∧
    Model out.state (pre ++ out.suffix) (run E (1+pre.length) out.suffix h) ∧
    (∃ cells order shape, CertificateMachine.Model out.state.base cells order shape ∧
      Equiv (interpret cells shape) (run E 1 (pre ++ out.suffix) (Size.initial r V)) ∧
      CertificateLeafMap.Rep out.state.done shape ∧
      (CertificateFootprint.allocated out.state.base.certificate).length ≤
        2*(V.length+Size.arcs E V)+3) ∧
    out.charge ≤ 50*mass (fun v => (succ v).length) (remaining V pre) +
      2*mass (fun v => (pred v).length) (remaining V pre)+45*(remaining V pre).length+6 := by
  let out := LeafCompletion.finish succ pred r V.length (1+pre.length) state
  have hready := ready_equiv E r V pre h _ (ready_prefix E r V pre hr hn hne hv) he
  have hc := LeafCompletion.finish_correct_cost E succ pred r V pre (1+pre.length) V.length h state
    hsucc hsn hpred hclosed hready hm (List.length_filter_le _ V)
  have hsuffix := (Execution.valid_equiv E r pre (1+pre.length) out.suffix he).mp hc.1
  have ho : RootedOrder E r V (pre ++ out.suffix) := by
    refine ⟨?_,hc.2.1.unique,hc.2.2.2.1,?_⟩
    · have hp := prefix_root E r V pre hne hv
      cases pre with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => exact hp
    · exact (valid_append E r [] pre out.suffix 1 _).mpr ⟨hv,by simpa using hsuffix⟩
  have hmodel := hc.2.2.2.2.1
  obtain ⟨cells,order,shape,hbase,hhistory,hdone⟩ := hmodel.2
  have hrun : Equiv (run E (1+pre.length) out.suffix h)
      (run E 1 (pre ++ out.suffix) (Size.initial r V)) := by
    rw [run_append]
    exact run_equiv E (1+pre.length) out.suffix he
  have hfull := hhistory.trans hrun
  refine ⟨ho,hc.2.2.1,hmodel,⟨cells,order,shape,hbase,hfull,hdone,?_⟩,hc.2.2.2.2.2⟩
  exact CertificateFootprint.recorded_storage_bound out.state.base.certificate shape cells E r V
    (pre ++ out.suffix) hbase.certificate hbase.footprint hfull hr hn ho.2.1 hc.2.1.subset

end DynamicLexBFS.LeafFinish
