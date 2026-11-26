module
public import StoredCost

@[expose] public section

/-! Complete prefix-to-output results expose the actual stored certificate,
its node count and suffix-event charge. Efficient construction of the
corrected boundary input and auxiliary indices remain separate tasks. -/
namespace DynamicLexBFS.StoredFinish
open History Completion CertificateHeap StoredMachine IndexedCost
variable {α : Type} [DecidableEq α]

theorem complete_prefix_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V pre : List α) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V))
    (he : Equiv h (run E 1 pre (Size.initial r V))) (hm : Model state pre h) :
    let out := StoredCompletion.finish succ pred r V.length (1+pre.length) state
    RootedOrder E r V (pre ++ out.suffix) ∧
    Terminal E r (pre ++ out.suffix) (run E (1+pre.length) out.suffix h) ∧
    (∃ cells order shape, CertificateMachine.Model out.state.base cells order shape ∧
      Equiv (interpret cells shape) (run E 1 (pre ++ out.suffix) (Size.initial r V)) ∧
      (CertificateFootprint.allocated out.state.base.certificate).length ≤
        2 * (V.length + Size.arcs E V) + 3) ∧
    out.charge ≤ 50 * mass (fun v => (succ v).length) (remaining V pre) +
      2 * mass (fun v => (pred v).length) (remaining V pre) + 40 * (remaining V pre).length + 6 := by
  let out := StoredCompletion.finish succ pred r V.length (1+pre.length) state
  have hready := ready_equiv E r V pre h _ (ready_prefix E r V pre hr hn hne hv) he
  have hc := StoredCompletion.finish_correct E succ pred r V pre (1+pre.length) V.length h state
    hsucc hsn hpred hclosed hready hm (List.length_filter_le _ V)
  have hsuffix := (Execution.valid_equiv E r pre (1+pre.length) out.suffix he).mp hc.1
  have ho : RootedOrder E r V (pre ++ out.suffix) := by
    refine ⟨?_,hc.2.1.unique,hc.2.2.2.1,?_⟩
    · have hp := prefix_root E r V pre hne hv
      cases pre with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => exact hp
    · exact (valid_append E r [] pre out.suffix 1 _).mpr ⟨hv,by simpa using hsuffix⟩
  obtain ⟨cells,order,shape,hbase,hhistory⟩ := hc.2.2.2.2.2
  have hrun : Equiv (run E (1+pre.length) out.suffix h)
      (run E 1 (pre ++ out.suffix) (Size.initial r V)) := by
    rw [run_append]
    exact run_equiv E (1+pre.length) out.suffix he
  have hfull := hhistory.trans hrun
  refine ⟨ho,hc.2.2.1,⟨cells,order,shape,hbase,hfull,?_⟩,?_⟩
  · exact CertificateFootprint.recorded_storage_bound out.state.base.certificate shape cells E r V
      (pre ++ out.suffix) hbase.certificate hbase.footprint hfull hr hn ho.2.1 hc.2.1.subset
  · exact StoredCost.finish_linear_charge E succ pred r V pre (1+pre.length) V.length h state
      hsucc hsn hpred hready hm

omit [DecidableEq α] in
theorem bounded_equiv (T : Nat) {left right : Tree α} (he : Equiv left right) :
    Bounded T left ↔ Bounded T right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [Bounded,ihl,ihr]

omit [DecidableEq α] in
theorem events_equiv (T : Nat) {left right : Tree α} (he : Equiv left right) :
    EventCharge.laterEvents T left = EventCharge.laterEvents T right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [EventCharge.laterEvents,ihl,ihr]

/-- Instantiate the suffix-event theorem on the certificate actually
recorded by StoredCompletion, including vertices from the old residue. -/
theorem recorded_event_charge (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V pre : List α) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V))
    (he : Equiv h (run E 1 pre (Size.initial r V))) (hm : Model state pre h) :
    let out := StoredCompletion.finish succ pred r V.length (1+pre.length) state
    ∃ cells order shape, CertificateMachine.Model out.state.base cells order shape ∧
      Equiv (interpret cells shape) (run E (1+pre.length) out.suffix h) ∧
      EventCharge.laterEvents pre.length (interpret cells shape) ≤
        (remaining V pre).length + Size.weight (Size.degree E V) (remaining V pre) := by
  let out := StoredCompletion.finish succ pred r V.length (1+pre.length) state
  have hready := ready_equiv E r V pre h _ (ready_prefix E r V pre hr hn hne hv) he
  have hc := StoredCompletion.finish_correct E succ pred r V pre (1+pre.length) V.length h state
    hsucc hsn hpred hclosed hready hm (List.length_filter_le _ V)
  have hb : Bounded pre.length h := (bounded_equiv pre.length he).mpr
    (run_bounded E pre 1 pre.length _
      (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega))
  have hvertices : (vertices h).Perm V :=
    he.vertices.trans ((run_vertices E 1 pre _).trans (Size.initial_vertices r V hr))
  have hnodup : out.suffix.Nodup := (List.nodup_append.mp hc.2.1.unique).2.1
  have hsubset : out.suffix ⊆ remaining V pre := by
    intro v hmem
    apply (mem_remaining V pre v).mpr
    refine ⟨hc.2.1.subset (List.mem_append_right pre hmem),?_⟩
    intro hpre
    exact (List.nodup_append.mp hc.2.1.unique).2.2 v hpre v hmem rfl
  obtain ⟨cells,order,shape,hbase,hhistory⟩ := hc.2.2.2.2.2
  refine ⟨cells,order,shape,hbase,hhistory,?_⟩
  rw [events_equiv pre.length hhistory]
  exact EventCharge.suffix_event_charge pre.length (1+pre.length) E out.suffix V (remaining V pre) h
    hb (members_nodup state pre h hm) hvertices hnodup hsubset

end DynamicLexBFS.StoredFinish
