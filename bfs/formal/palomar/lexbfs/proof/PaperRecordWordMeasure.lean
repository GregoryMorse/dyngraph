module
public import PaperExtractionWordCorrect

@[expose] public section

/-! Execute graph measurement in the same read-only word-RAM input model.
The row length is computed by the existing charged list recursion; it is
not an uncharged metadata query. Measurement leaves dictionary state intact. -/
namespace DynamicLexBFS.PaperRecordWordMeasure
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

theorem count_exact (L : List Nat) :
    PaperRecordingRecord.count L=⟨L.length,64*(L.length+1),0⟩ := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [PaperRecordingRecord.count,ih,List.length_cons]
    congr 1 <;> omega

def measure (width : Nat) (graph : PaperRecordingWordGraph.Graph) : List Nat → Program width (Nat × Nat)
  | [] => .halt (0,0) 64
  | v::vs => bind (measure width graph vs) (fun rest =>
      bind (PaperRecordingWordGraph.read width graph v) (fun row =>
        let counted := PaperRecordingRecord.count row
        .halt (rest.1+1,counted.value+rest.2) (counted.words+64)))

theorem measure_meaning (width bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (succ : Nat → List Nat) (V : List Nat) (c : Cursor) (records : List Entry)
    (hg : PaperRecordingWordGraph.Rep bits graph succ)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) :
    meaning (measure width graph V) c records=
      ⟨(V.length,NamedReplay.rowWork succ V),records,c,
        128*NamedReplay.rowWork succ V+320*V.length+64,0⟩ := by
  induction V generalizing c records with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih c records (fun w hw => hv w (List.mem_cons_of_mem v hw))
    have hr := PaperRecordingWordGraph.read_meaning width bits graph succ v c records hg
      (PaperMemberWordModel.vertex_bound bits v (hv v List.mem_cons_self))
    simp only [measure,meaning_bind,ht,hr,count_exact,meaning]
    simp only [NamedReplay.rowWork,List.map_cons,List.sum_cons,List.length_cons]
    congr 1 <;> omega

theorem measure_source (succ : Nat → List Nat) (V : List Nat) :
    (PaperRecordingRecord.measure succ V).value=(V.length,NamedReplay.rowWork succ V) := by
  rw [(PaperRecordingRecord.measure_refines succ V).1,GraphMeasure.measure_correct_cost]

end DynamicLexBFS.PaperRecordWordMeasure
