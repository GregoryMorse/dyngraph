module
public import PaperGroupingSource

@[expose] public section

namespace DynamicLexBFS.PaperGroupingCollect
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMemberWordModel

def collect (width bits : Nat) : List Nat → Program width (List (Nat × Nat))
  | [] => .halt [] 64
  | v::vs => bind (readOwner width bits v) (fun owner =>
      bind (collect width bits vs) (fun tail =>
        .halt (match owner with | none => tail | some cell => (v,cell)::tail) 64))

theorem collect_correct {width : Nat} (bits : Nat) (neighbors : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hw : 2*bits+4≤width)
    (hv : ∀ v,v∈neighbors → Vertex bits v) :
    let view := meaning (collect width bits neighbors) c records
    view.answer=(PaperRecordingGroups.collect state.owner neighbors).value ∧ view.records=records ∧
    view.words=64*(neighbors.length+1) ∧ view.calls=neighbors.length := by
  induction neighbors generalizing c with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    have ht := ih (PaperLinearPolicy.choose c records.length) (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have hr := read_meaning (width:=width) bits v records state c hm (by omega) (hv v List.mem_cons_self)
    simp only [collect,meaning_bind,hr,meaning]
    refine ⟨?_,ht.2.1,?_,?_⟩
    · rw [ht.1,PaperGroupingSource.collect_cons]
      rfl
    · have hw' := ht.2.2.1
      change 0+((meaning (collect width bits vs) (PaperLinearPolicy.choose c records.length) records).words+64)=64*((v::vs).length+1)
      simp only [List.length_cons]
      omega
    · have hc' := ht.2.2.2
      change 1+((meaning (collect width bits vs) (PaperLinearPolicy.choose c records.length) records).calls+0)=(v::vs).length
      simp only [List.length_cons]
      omega

theorem collected_bounds (bits : Nat) (neighbors : List Nat) (state : IndexedCells.State Nat)
    (hc : Closed bits state) (hv : ∀ v,v∈neighbors → Vertex bits v) :
    ∀ z,z∈(PaperRecordingGroups.collect state.owner neighbors).value → Cell bits z.2 ∧ Vertex bits z.1 := by
  induction neighbors with
  | nil => intro z hz;cases hz
  | cons v vs ih =>
    have ht := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    intro z hz
    cases ho : state.owner v with
    | none => exact ht z (by simpa only [PaperRecordingGroups.collect,ho] using hz)
    | some cell =>
      have hmem : z=(v,cell) ∨ z∈(PaperRecordingGroups.collect state.owner vs).value := by
        simpa only [PaperRecordingGroups.collect,ho,List.mem_cons] using hz
      rcases hmem with he | he
      · cases he
        exact ⟨hc.owners v cell (vertex_bound bits v (hv v List.mem_cons_self)) ho,hv v List.mem_cons_self⟩
      · exact ht z he

theorem grouped_bounds (bits : Nat) (xs : List (Nat × Nat))
    (hx : ∀ z,z∈xs → Cell bits z.2 ∧ Vertex bits z.1) :
    ∀ g,g∈(PaperRecordingGroups.group xs).value → Cell bits g.1 ∧ ∀ v,v∈g.2 → Vertex bits v := by
  intro g hg
  rw [(PaperRecordingGroups.group_refines xs).1,FringeGrouping.groups_correct] at hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  have hkm := ((FringeGrouping.firstKeys_mem (fun _ => false) xs k).mp hk).2
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hkm
  refine ⟨by rw [←he];exact (hx z hz).1,?_⟩
  intro v hv
  obtain ⟨entry,hentry,heq⟩ := List.mem_map.mp hv
  have hin := (List.mem_filter.mp hentry).1
  rw [←heq]
  exact (hx entry hin).2

end DynamicLexBFS.PaperGroupingCollect
