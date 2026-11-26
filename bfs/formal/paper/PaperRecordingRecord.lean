module
public import PaperRecordingRun
public import PaperRecordingExtract
public import CandidateBounds

@[expose] public section

/-! Full same-program canonical recording: graph measurement, actual
initialization/named replay, then actual heap/member extraction. The old
extraction counter is used only through its proved complete client-cost
normalization. No total word/request bound is a caller hypothesis. -/
namespace DynamicLexBFS.PaperRecordingRecord
open History Completion PaperVerifierMeter
variable {α : Type}

def count : List α → Result Nat
  | [] => ⟨0,64,0⟩
  | _::vs =>
      let tail := count vs
      ⟨tail.value+1,tail.words+64,tail.requests⟩

theorem count_refines (L : List α) :
    (count L).value=(GraphMeasure.count L).1 ∧ units (count L) ≤ 128*L.length+64 := by
  induction L with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [count,GraphMeasure.count,ih.1]
    · simp only [count,units,List.length_cons] at *
      omega

def measure (succ : α → List α) : List α → Result (Nat × Nat)
  | [] => ⟨(0,0),64,0⟩
  | v::vs =>
      let tail := measure succ vs
      let row := count (succ v)
      ⟨(tail.value.1+1,row.value+tail.value.2),tail.words+row.words+64,tail.requests+row.requests+1⟩

theorem measure_refines (succ : α → List α) (V : List α) :
    (measure succ V).value=(GraphMeasure.measure succ V).1 ∧
      units (measure succ V) ≤ 512*(V.length+NamedReplay.rowWork succ V+1) := by
  induction V with
  | nil => exact ⟨rfl,by change 64 ≤ 512; decide⟩
  | cons v vs ih =>
    have hr := count_refines (succ v)
    refine ⟨?_,?_⟩
    · simp only [measure,GraphMeasure.measure,ih.1,hr.1]
    · simp only [measure,units,List.length_cons,NamedReplay.rowWork,List.map_cons,List.sum_cons]
      simp only [units,NamedReplay.rowWork] at ih hr
      omega

variable [DecidableEq α]

def record (succ : α → List α) (r : α) (V order : List α) : Result (Option (Tree α)) :=
  let measured := measure succ V
  let out := PaperRecordingRun.search succ r V order
  match out.value with
  | none => ⟨none,measured.words+out.words+64,measured.requests+out.requests⟩
  | some state =>
      let extracted := PaperRecordingExtract.extract state
        (2*(measured.value.1+measured.value.2)+3) measured.value.1
      ⟨extracted.value,measured.words+out.words+extracted.words+64,
        measured.requests+out.requests+extracted.requests⟩

theorem record_refines (succ : α → List α) (r : α) (V order : List α) :
    (record succ r V order).value=(NamedVerifier.record succ r V order).1 := by
  have hm := measure_refines succ V
  have hs := PaperRecordingRun.search_refines succ r V order
  cases hsearch : (NamedInitial.search succ r V order).1 with
  | none => simp only [record,hs.1,hsearch,NamedVerifier.record]
  | some state =>
    have he := PaperRecordingExtract.extract_refines state
      (2*((GraphMeasure.measure succ V).1.1+(GraphMeasure.measure succ V).1.2)+3)
      (GraphMeasure.measure succ V).1.1
    simp only [record,hm.1,hs.1,hsearch,he.1,NamedVerifier.record]

theorem record_correct_units (E : α → α → Bool) (succ : α → List α) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup) :
    ∃ actual, (record succ r V order).value=some actual ∧
      Equiv actual (run E 1 order (Size.initial r V)) ∧
      TreeCompare.weight actual ≤ 3*V.length+2*Size.arcs E V+3 ∧
      units (record succ r V order) ≤ 2097152*(V.length+Size.arcs E V+1) := by
  obtain ⟨state,hsearch,_,_⟩ := NamedInitial.search_correct_cost E succ r V order hr hn ho ha hs
  obtain ⟨actual,hbuilt,heq,hweight,hcharge⟩ := NamedVerifier.record_correct_cost E succ r V order hr hn hc ho ha hs
  have hrows := NamedInitial.row_work_arcs E succ V hn hc ha hs
  have hmeasure := GraphMeasure.measure_correct_cost succ V
  rw [hrows] at hmeasure
  have hm := measure_refines succ V
  have hrun := PaperRecordingRun.search_refines succ r V order
  have hx := PaperRecordingExtract.extract_refines state (2*(V.length+Size.arcs E V)+3) V.length
  have hlen := CandidateBounds.order_length E r V order hr hn ho
  have hsubset : ∀ v ∈ order, v ∈ V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have horderRows : NamedReplay.rowWork succ order ≤ NamedReplay.rowWork succ V :=
    Size.weight_subset (fun v => (succ v).length) order V ho.2.1 hsubset
  have hpaid : (StoredReadModel.extract state (2*(V.length+Size.arcs E V)+3) V.length).2 ≤
      (NamedVerifier.record succ r V order).2 := by
    simp only [NamedVerifier.record,hmeasure,hsearch]
    omega
  refine ⟨actual,(record_refines succ r V order).trans hbuilt,heq,hweight,?_⟩
  simp only [record,hm.1,hmeasure,hrun.1,hsearch,units]
  simp only [units,hrows] at hm hrun hx horderRows
  omega

end DynamicLexBFS.PaperRecordingRecord
