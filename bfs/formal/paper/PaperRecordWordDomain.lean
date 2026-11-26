module
public import PaperRecordWordMeasure

@[expose] public section

/-! Discharge the recorder's semantic/source/fuel hypotheses from the paper's
given replay-valid order and graph. No final model or total cost is an input. -/
namespace DynamicLexBFS.PaperRecordWordDomain
open History Completion

theorem paper_bounds (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup) :
    order.length≤V.length ∧ NamedReplay.rowWork succ order≤Size.arcs E V ∧
      Size.nodes (run E 1 order (Size.initial r V))≤2*(V.length+Size.arcs E V)+3 ∧
      (vertices (run E 1 order (Size.initial r V))).length=V.length := by
  have hsubset : ∀ v∈order,v∈V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have hrows := NamedInitial.row_work_arcs E succ V hn hc ha hs
  have hwork : NamedReplay.rowWork succ order≤NamedReplay.rowWork succ V :=
    Size.weight_subset (fun v => (succ v).length) order V ho.2.1 hsubset
  refine ⟨CandidateBounds.order_length E r V order hr hn ho,?_,
    Size.certificate_size_bound E r V order hr hn ho.2.1 hsubset,?_⟩
  · rw [←hrows];exact hwork
  · exact ((run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V hr)).length_eq

theorem source_model (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup) :
    ∃ state,(PaperRecordingRun.search succ r V order).value=some state ∧
      StoredMachine.Model state order (run E 1 order (Size.initial r V)) ∧
      RootHeader.Safe state.base.certificate 1 := by
  obtain ⟨state,he,hm,_⟩ := NamedInitial.search_correct_cost E succ r V order hr hn ho ha hs
  refine ⟨state,(PaperRecordingRun.search_refines succ r V order).1.trans he,hm,?_⟩
  exact RootHeader.search_safe succ r V order state he

theorem row_bound (succ : Nat → List Nat) (V : List Nat) (v : Nat) (hv : v∈V) :
    (succ v).length≤NamedReplay.rowWork succ V := by
  induction V with
  | nil => cases hv
  | cons w ws ih =>
    have he : v=w ∨ v∈ws := List.mem_cons.mp hv
    simp only [NamedReplay.rowWork,List.map_cons,List.sum_cons]
    rcases he with he | he
    · subst v;omega
    · have ht := ih he
      simp only [NamedReplay.rowWork] at ht
      omega

theorem measurement_domain (bits : Nat) (succ : Nat → List Nat) (V headPart tail : List Nat)
    (he : V=headPart++tail) (hmargin : 2*(V.length+NamedReplay.rowWork succ V+4)<2^bits) :
    let measured := (PaperRecordingRecord.measure succ tail).value
    measured.1<2^bits ∧ measured.2<2^bits ∧ measured.1+measured.2<2^bits ∧
      2*(measured.1+measured.2)+3<2^bits ∧
      ∀ v,v∈tail → ∀ p q,succ v=p++q → (PaperRecordingRecord.count q).value<2^bits := by
  have hlen : V.length=headPart.length+tail.length := by rw [he,List.length_append]
  have hmass : NamedReplay.rowWork succ V=NamedReplay.rowWork succ headPart+NamedReplay.rowWork succ tail := by
    rw [he];simp only [NamedReplay.rowWork,List.map_append,List.sum_append]
  simp only [PaperRecordWordMeasure.measure_source]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro v hv p q hq
  have hv' : v∈V := by rw [he];exact List.mem_append_right headPart hv
  have hb := row_bound succ V v hv'
  have hq' : (succ v).length=p.length+q.length := by rw [hq,List.length_append]
  rw [PaperRecordWordMeasure.count_exact]
  change q.length<2^bits
  omega

end DynamicLexBFS.PaperRecordWordDomain
