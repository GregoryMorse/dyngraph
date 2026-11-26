module
public import StoredCut

@[expose] public section

/-! The ordered lookup input is derived from the actual stored history.
The preparation program reads indices; tree traversals below occur only
in its specification. Enumerating an old suffix/residue remains separate. -/
namespace DynamicLexBFS.StoredFringeInput
open History CertificateHeap
variable {α : Type}

theorem prepare_rows (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (rows : List (α × Nat))
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : rows ⊆ CertificateLeafMap.locations cells shape) :
    (LeafInput.prepare state done (rows.map Prod.fst)).1 = rows := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    have hz := hr (List.mem_cons_self)
    have hlookup := ((CertificateLeafMap.locate_correct_cost state done cells order shape hm hd z.1).1 z.2).mpr hz
    have htail := ih (fun _ hz => hr (List.mem_cons_of_mem z hz))
    simp only [List.map_cons,LeafInput.prepare,hlookup,Option.getD_some,htail]

theorem prepare_live (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (T : Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape) :
    (LeafInput.prepare state done ((StoredCut.liveLeaves cells T shape).map Prod.fst)).1 =
      StoredCut.liveLeaves cells T shape :=
  prepare_rows state done cells order shape _ hm hd (StoredCut.live_sublist cells T shape).subset

theorem prepare_length (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) : (LeafInput.prepare state done input).1.length = input.length := by
  have h := congrArg List.length (LeafInput.prepare_vertices state done input)
  simpa only [List.length_map] using h

variable [DecidableEq α]

theorem recorded_live_order (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (cells : Nat → List α) (shape : Shape α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V))) :
    (StoredCut.liveLeaves cells pre.length shape).map Prod.fst =
      suffix ++ (fringe (interpret cells shape)).flatten := by
  have h := HistoryLinear.stored_live_order E r V pre suffix (interpret cells shape) hr hn hv he
  simpa only [StoredCut.live_vertices,HistoryLinear.liveLeaves_vertices] using h

theorem prepare_recorded (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V))) :
    (LeafInput.prepare state done (suffix ++ (fringe (interpret cells shape)).flatten)).1 =
      StoredCut.liveLeaves cells pre.length shape := by
  rw [← recorded_live_order E r V pre suffix cells shape hr hn hv he]
  exact prepare_live state done cells order shape pre.length hm hd

/-- Indexed lookup followed by the actual parent walk gives the ordered
cut labels. Neither dense reindexing nor a desired target list is an input. -/
theorem stored_ordered_targets (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V))) :
    ((LeafInput.prepare state done (suffix ++ (fringe (interpret cells shape)).flatten)).1.map
      (fun z => (z.1,MemoWalk.target
        (StoredCertificateWalk.forest state.certificate shape pre.length hm.certificate hm.footprint) z.2))) =
      StoredCut.cutLabels cells pre.length shape := by
  rw [prepare_recorded E r V pre suffix state done cells order shape hm hd hr hn hv he]
  apply StoredCut.stored_cut_targets
  exact (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))

end DynamicLexBFS.StoredFringeInput
