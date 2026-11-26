module
public import PaperBoundaryCorrectMean

@[expose] public section

/-! The maintained done-leaf index realizes the existing visited predicate.
The old replay derives this fact; each executed pop preserves it. No second
prefix scan, visited-table initialization or representation is required. -/
namespace DynamicLexBFS.PaperDoneVisited
open History CertificateHeap HistoryLinear

theorem rows_pieces (cells : Nat → List Nat) (shape : Shape Nat) (v : Nat) :
    (∃ i,(v,i)∈CertificateLeafMap.rows shape) ↔
      ∃ time,Tree.done v time∈pieces (interpret cells shape) := by
  induction shape with
  | cell i c => simp [CertificateLeafMap.rows,interpret,pieces]
  | done i w time => simp [CertificateLeafMap.rows,interpret,pieces,eq_comm]
  | branch i k time left right ihl ihr =>
    simpa only [CertificateLeafMap.rows,interpret,pieces,List.mem_append,exists_or] using or_congr ihl ihr

theorem selected_done (stamps : List (Nat × Nat)) (v : Nat) :
    (∃ time,Tree.done v time∈selected stamps) ↔ v∈stamps.map Prod.fst := by
  induction stamps with
  | nil => simp [selected]
  | cons z zs ih =>
    rcases z with ⟨w,time⟩
    change (∃ t,Tree.done v t∈Tree.done w time::selected zs) ↔ v∈w::zs.map Prod.fst
    constructor
    · rintro ⟨t,hm⟩
      rcases List.mem_cons.mp hm with he | ht
      · have same : v=w := by cases he;rfl
        exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _ (ih.mp ⟨t,ht⟩)
    · intro hm
      rcases List.mem_cons.mp hm with he | ht
      · subst v;exact ⟨time,List.mem_cons_self⟩
      · obtain ⟨t,hm⟩ := ih.mpr ht
        exact ⟨t,List.mem_cons_of_mem _ hm⟩

theorem serial_seen (cells : Nat → List Nat) (shape : Shape Nat) (done : CertificateLeafMap.Map Nat)
    (seen : List Nat) (hd : CertificateLeafMap.Rep done shape)
    (hs : Serial (interpret cells shape) (stamp 1 seen)) :
    IndexedReach.Seen (fun v => (done v).isSome) seen := by
  intro v
  have query : (done v).isSome=true ↔ ∃ i,done v=some i := by cases done v <;> simp
  have rows : (∃ i,done v=some i) ↔ ∃ i,(v,i)∈CertificateLeafMap.rows shape :=
    exists_congr (fun i => hd v i)
  rw [query,rows,rows_pieces,hs]
  constructor
  · rintro ⟨time,hm⟩
    rcases List.mem_append.mp hm with hm | hm
    · have selectedMember := (selected_done (stamp 1 seen) v).mp ⟨time,hm⟩
      simpa only [stamp_vertices] using selectedMember
    · obtain ⟨C,_,impossible⟩ := List.mem_map.mp hm
      cases impossible
  · intro hv
    have selectedMember : v∈(stamp 1 seen).map Prod.fst := by rw [stamp_vertices];exact hv
    obtain ⟨time,hm⟩ := (selected_done (stamp 1 seen) v).mpr selectedMember
    exact ⟨time,List.mem_append_left _ hm⟩

theorem recorded_visited (E : Nat → Nat → Bool) (r : Nat) (V seen : List Nat)
    (cells : Nat → List Nat) (shape : Shape Nat) (done : CertificateLeafMap.Map Nat)
    (visited : Nat → Bool) (hr : r∈V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 seen (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 seen (Size.initial r V)))
    (hd : CertificateLeafMap.Rep done shape) (hs : IndexedReach.Seen visited seen) :
    visited=(fun v => (done v).isSome) := by
  have serial := HistoryLinear.serial_equiv _ _ _ he (HistoryLinear.recorded_serial E r V seen hr hn hv)
  have indexed := serial_seen cells shape done seen hd serial
  funext v
  exact Bool.eq_iff_iff.mpr ((hs v).trans (indexed v).symm)

theorem mark_put (visited : Nat → Bool) (done : CertificateLeafMap.Map Nat) (v target : Nat)
    (he : visited=(fun w => (done w).isSome)) :
    IndexedReach.mark visited v=(fun w => (CertificateLeafMap.put done v target w).isSome) := by
  funext w
  by_cases hw : w=v
  · simp only [IndexedReach.mark,CertificateLeafMap.put,ite_eq_left hw,Option.isSome_some]
  · simp only [IndexedReach.mark,CertificateLeafMap.put,ite_eq_right hw,he]

end DynamicLexBFS.PaperDoneVisited
