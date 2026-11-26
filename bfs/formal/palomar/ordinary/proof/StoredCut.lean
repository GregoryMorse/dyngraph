module
public import LeafInput
public import StoredCertificateFringe

@[expose] public section

/-! Cut semantics use the persistent handles themselves. The recursive
lists here are ghost specifications, never a reindexing performed by the
memoized reconstruction. Field agreement is derived from the actual heap. -/
namespace DynamicLexBFS.StoredCut
open History CertificateHeap MemoWalk
variable {α : Type}

def liveLeaves (cells : Nat → List α) (T : Nat) : Shape α → List (α × Nat)
  | .cell i c => (cells c).map (fun v => (v,i))
  | .done i v t => if T < t then [(v,i)] else []
  | .branch _ _ _ left right => liveLeaves cells T left ++ liveLeaves cells T right

def cutLabels (cells : Nat → List α) (T : Nat) : Shape α → List (α × Nat)
  | .cell i c => (cells c).map (fun v => (v,i))
  | .done i v t => if T < t then [(v,i)] else []
  | .branch i _ t left right => if T < t then
      (vertices (interpret cells left) ++ vertices (interpret cells right)).map (fun v => (v,i))
    else cutLabels cells T left ++ cutLabels cells T right

def cutCells (cells : Nat → List α) (T : Nat) : Shape α → List (Nat × List α)
  | .cell i c => if cells c = [] then [] else [(i,cells c)]
  | .done i v t => if T < t then [(i,[v])] else []
  | .branch i _ t left right => if T < t then
      let C := vertices (interpret cells left) ++ vertices (interpret cells right)
      if C = [] then [] else [(i,C)]
    else cutCells cells T left ++ cutCells cells T right

def Represents (F : Forest) (T : Nat) : Shape α → Nat → Nat → Prop
  | .cell i _, parent, born | .done i _ _, parent, born =>
      F.parent i = parent ∧ F.later i = decide (T < born)
  | .branch i _ time left right, parent, born =>
      (F.parent i = parent ∧ F.later i = decide (T < born)) ∧
        Represents F T left i time ∧ Represents F T right i time

theorem represents_root (F : Forest) (T : Nat) (shape : Shape α) (parent born : Nat)
    (hr : Represents F T shape parent born) :
    F.parent (root shape) = parent ∧ F.later (root shape) = decide (T < born) := by
  cases shape with
  | cell _ _ => exact hr
  | done _ _ _ => exact hr
  | branch _ _ _ _ _ => exact hr.1

theorem stored_represents (state : CertificateRecord.State α) (whole shape : Shape α) (T parent born : Nat)
    (hv : CertificateRecord.Valid state whole) (he : CertificateFootprint.Exact state whole)
    (hr : CertificateHeap.Rep state.heap parent born shape) :
    Represents (StoredCertificateWalk.forest state whole T hv he) T shape parent born := by
  induction shape generalizing parent born with
  | cell i c =>
    exact StoredCertificateWalk.forest_fields state whole T hv he i ⟨parent,born,.cell c⟩ hr
  | done i v t =>
    exact StoredCertificateWalk.forest_fields state whole T hv he i ⟨parent,born,.done v t⟩ hr
  | branch i k t left right ihl ihr =>
    exact ⟨StoredCertificateWalk.forest_fields state whole T hv he i
      ⟨parent,born,.branch k t (root left) (root right)⟩ hr.1,
      ihl i t hr.2.1,ihr i t hr.2.2⟩

theorem post_cut_targets (F : Forest) (cells : Nat → List α) (T : Nat) (shape : Shape α)
    (parent born : Nat) (hr : Represents F T shape parent born)
    (hc : Fringe.Chronological born (interpret cells shape)) (ht : T < born) :
    (liveLeaves cells T shape).map (fun z => (z.1,target F z.2)) =
      (vertices (interpret cells shape)).map (fun v => (v,target F parent)) := by
  induction shape generalizing parent born with
  | cell i c =>
    have hi : target F i = target F parent := by
      rw [target,hr.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hr.1]
    simp [liveLeaves,interpret,vertices,List.map_map,hi]
  | done i v t =>
    have hi : target F i = target F parent := by
      rw [target,hr.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hr.1]
    have hs : T < t := by change born ≤ t at hc; omega
    simp [liveLeaves,interpret,vertices,hs,hi]
  | branch i k t left right ihl ihr =>
    have hi : target F i = target F parent := by
      rw [target,hr.1.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hr.1.1]
    have hs : T < t := by have hb := hc.1; omega
    simp only [liveLeaves,List.map_append,interpret,vertices]
    rw [ihl i t hr.2.1 hc.2.1 hs,ihr i t hr.2.2 hc.2.2 hs]
    simp only [hi]

theorem cut_targets (F : Forest) (cells : Nat → List α) (T : Nat) (shape : Shape α)
    (parent born : Nat) (hr : Represents F T shape parent born)
    (hc : Fringe.Chronological born (interpret cells shape)) (ht : born ≤ T) :
    (liveLeaves cells T shape).map (fun z => (z.1,target F z.2)) = cutLabels cells T shape := by
  induction shape generalizing parent born with
  | cell i c =>
    have hi : target F i = i := by rw [target,hr.2]; simp [Nat.not_lt.mpr ht]
    simp [liveLeaves,cutLabels,List.map_map,hi]
  | done i v t =>
    have hi : target F i = i := by rw [target,hr.2]; simp [Nat.not_lt.mpr ht]
    simp only [liveLeaves,cutLabels]; split <;> simp [hi]
  | branch i k t left right ihl ihr =>
    have hi : target F i = i := by rw [target,hr.1.2]; simp [Nat.not_lt.mpr ht]
    simp only [liveLeaves,List.map_append,cutLabels]
    by_cases hs : T < t
    · rw [ite_eq_left hs,post_cut_targets F cells T left i t hr.2.1 hc.2.1 hs,
        post_cut_targets F cells T right i t hr.2.2 hc.2.2 hs]
      simp only [hi]
    · rw [ite_eq_right hs,ihl i t hr.2.1 hc.2.1 (by omega),ihr i t hr.2.2 hc.2.2 (by omega)]

theorem stored_cut_targets (state : CertificateRecord.State α) (shape : Shape α)
    (cells : Nat → List α) (T : Nat) (hv : CertificateRecord.Valid state shape)
    (he : CertificateFootprint.Exact state shape) (hc : Fringe.Chronological 0 (interpret cells shape)) :
    (liveLeaves cells T shape).map (fun z => (z.1,target (StoredCertificateWalk.forest state shape T hv he) z.2)) =
      cutLabels cells T shape :=
  cut_targets _ cells T shape 0 0 (stored_represents state shape shape T 0 0 hv he hv.stored) hc (Nat.zero_le T)

theorem live_vertices (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    (liveLeaves cells T shape).map Prod.fst = HistoryLinear.liveVertices T (interpret cells shape) := by
  induction shape with
  | cell i c => simp [liveLeaves,interpret,HistoryLinear.liveVertices,List.map_map,Function.comp_def]
  | done i v t => simp only [liveLeaves,interpret,HistoryLinear.liveVertices]; split <;> rfl
  | branch _ _ _ _ _ ihl ihr =>
    simp only [liveLeaves,List.map_append,interpret,HistoryLinear.liveVertices,ihl,ihr]

theorem live_sublist (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    (liveLeaves cells T shape).Sublist (CertificateLeafMap.locations cells shape) := by
  induction shape with
  | cell _ _ => exact .refl _
  | done _ _ _ => simp only [liveLeaves,CertificateLeafMap.locations]; split <;> simp
  | branch _ _ _ _ _ ihl ihr => exact ihl.append ihr

theorem cutCells_fringe (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    (cutCells cells T shape).map Prod.snd = fringe (cut T (interpret cells shape)) := by
  induction shape with
  | cell _ _ => simp only [cutCells,interpret,cut,fringe]; split <;> rfl
  | done _ _ _ => simp only [cutCells,interpret,cut]; split <;> simp [fringe]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [cutCells,interpret,cut]; split
    · simp only [fringe]; split <;> rfl
    · simp only [List.map_append,fringe,ihl,ihr]

theorem cutCells_labels (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    FringeExact.encode (cutCells cells T shape) = cutLabels cells T shape := by
  induction shape with
  | cell _ _ => simp only [cutCells,cutLabels,FringeExact.encode]; split <;> simp_all
  | done _ _ _ => simp only [cutCells,cutLabels,FringeExact.encode]; split <;> simp
  | branch _ _ _ _ _ ihl ihr =>
    simp only [cutCells,cutLabels]; split
    · split <;> simp_all [FringeExact.encode]
    · simp only [FringeExact.encode,List.flatMap_append] at ihl ihr ⊢
      rw [ihl,ihr]

theorem cutKeys_sublist (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    ((cutCells cells T shape).map Prod.fst).Sublist (handles shape) := by
  induction shape with
  | cell _ _ => simp only [cutCells]; split <;> simp [handles]
  | done _ _ _ => simp only [cutCells]; split <;> simp [handles]
  | branch i _ _ _ _ ihl ihr =>
    simp only [cutCells]; split
    · split <;> simp [handles]
    · simpa only [List.map_append,handles] using (ihl.append ihr).cons i

theorem groups_cutLabels (cells : Nat → List α) (T : Nat) (shape : Shape α)
    (hn : (handles shape).Nodup) :
    FringeGrouping.groups (cutLabels cells T shape) = cutCells cells T shape := by
  rw [← cutCells_labels]
  apply FringeExact.groups_encode _ ((cutKeys_sublist cells T shape).nodup hn)
  intro c hc
  exact Completion.fringe_cells_nonempty (cut T (interpret cells shape)) c.2 (by
    rw [← cutCells_fringe]; exact List.mem_map_of_mem hc)

end DynamicLexBFS.StoredCut
