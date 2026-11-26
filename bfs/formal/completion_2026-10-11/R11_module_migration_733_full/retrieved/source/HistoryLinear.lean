module
public import FringeInput

@[expose] public section


/-! Ordered leaf projection: legal recording leaves selected vertices in
selection order before all still-live cells. This is an invariant proved
from the recorded transitions, not an interval assumption on the input.
-/
namespace DynamicLexBFS.HistoryLinear
open History Size Completion Fringe FringeInput
variable {α : Type}

def pieces : Tree α → List (Tree α)
  | .cell C => if C = [] then [] else [.cell C]
  | .done v t => [.done v t]
  | .branch _ _ _ l r => pieces l ++ pieces r

def selected (stamps : List (α × Nat)) : List (Tree α) :=
  stamps.map (fun z => .done z.1 z.2)

def Serial (h : Tree α) (stamps : List (α × Nat)) : Prop :=
  pieces h = selected stamps ++ (fringe h).map Tree.cell

theorem pieces_vertices (h : Tree α) : (pieces h).flatMap vertices = vertices h := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [pieces,vertices,he]
  | done v t => simp [pieces,vertices]
  | branch _ _ _ _ _ ihl ihr => simp only [pieces,List.flatMap_append,ihl,ihr,vertices]

theorem pieces_fringe (h : Tree α) : (pieces h).flatMap fringe = fringe h := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [pieces,fringe,he]
  | done v t => simp [pieces,fringe]
  | branch _ _ _ _ _ ihl ihr => simp only [pieces,List.flatMap_append,ihl,ihr,fringe]

theorem selected_fringe (stamps : List (α × Nat)) : (selected stamps).flatMap fringe = [] := by
  induction stamps with
  | nil => rfl
  | cons z zs ih => simp [selected,fringe,selected] at *; exact ih

theorem open_pieces (Q : List (List α)) (hn : ∀ C ∈ Q, C ≠ []) :
    Q.flatMap (fun C => pieces (.cell C)) = Q.map Tree.cell := by
  induction Q with
  | nil => rfl
  | cons C Q ih =>
    have hc := hn C (by simp)
    have hr := ih (fun D hd => hn D (by simp [hd]))
    simp only [List.flatMap_cons,pieces,ite_eq_right hc,List.singleton_append,List.map_cons]
    exact congrArg (List.cons _) hr

theorem open_fringe (Q : List (List α)) (hn : ∀ C ∈ Q, C ≠ []) :
    (Q.map Tree.cell).flatMap fringe = Q := by
  induction Q with
  | nil => rfl
  | cons C Q ih =>
    have hc := hn C (by simp)
    have hr := ih (fun D hd => hn D (by simp [hd]))
    simp only [List.map_cons,List.flatMap_cons,fringe,ite_eq_right hc,List.singleton_append]
    exact congrArg (List.cons C) hr

theorem serial_of_pieces (h : Tree α) (stamps : List (α × Nat)) (Q : List (List α))
    (hn : ∀ C ∈ Q, C ≠ []) (hh : pieces h = selected stamps ++ Q.map Tree.cell) : Serial h stamps := by
  have hf := congrArg (List.flatMap fringe) hh
  rw [pieces_fringe,List.flatMap_append,selected_fringe,open_fringe Q hn,List.nil_append] at hf
  simpa only [Serial,hf] using hh

theorem fringe_sublist (h : Tree α) : (fringe h).flatten.Sublist (vertices h) := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [fringe,vertices,he]
  | done v t => simp [fringe,vertices]
  | branch _ _ _ _ _ ihl ihr => simpa only [fringe,List.flatten_append,vertices] using ihl.append ihr

theorem pieces_refine (h : Tree α) (v : α) (t : Nat) (A : α → Bool) :
    pieces (refine v t A h) = (pieces h).flatMap (fun p => pieces (refine v t A p)) := by
  induction h with
  | cell C =>
    by_cases he : C = []
    · simp [he,refine,MemberLists.record,embed,pieces]
    · simp [pieces,he]
  | done v t => simp [refine,pieces]
  | branch _ _ _ _ _ ihl ihr => simp only [refine,pieces,List.flatMap_append,ihl,ihr]

theorem pieces_pop [DecidableEq α] (h : Tree α) (v : α) (t : Nat) :
    pieces (pop v t h) = (pieces h).flatMap (fun p => pieces (pop v t p)) := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [he,pop,pieces]
  | done v t => simp [pop,pieces]
  | branch _ _ _ _ _ ihl ihr => simp only [pop,pieces,List.flatMap_append,ihl,ihr]

theorem refine_cell_pieces (p : α) (t : Nat) (A : α → Bool) (C : List α) :
    pieces (refine p t A (.cell C)) = (Partition.splitCell A C).map Tree.cell := by
  by_cases hh : C.filter A = []
  · have hm : C.filter (fun v => !A v) = C := by
      apply List.filter_eq_self.mpr
      intro v hv
      have he := (List.filter_eq_nil_iff.mp hh) v hv
      simpa using he
    simp only [refine,MemberLists.record,embed,pieces,
      Partition.splitCell,Partition.nonempty,hh,hm,ite_true,List.nil_append]
    split <;> rfl
  · simp only [refine,MemberLists.record,ite_eq_right hh,embed,pieces,
      Partition.splitCell,Partition.nonempty,List.map_append]
    split <;> simp_all

theorem refine_serial (h : Tree α) (stamps : List (α × Nat)) (p : α) (t : Nat)
    (A : α → Bool) (hs : Serial h stamps) : Serial (refine p t A h) stamps := by
  rw [Serial] at hs ⊢
  rw [pieces_refine,hs,List.flatMap_append,Partition.refine_fringe]
  have hd : (selected stamps).flatMap (fun z => pieces (refine p t A z)) = selected stamps := by
    clear hs
    induction stamps with
    | nil => rfl
    | cons z zs ih => simpa [selected,refine,pieces] using congrArg (List.cons (.done z.1 z.2)) ih
  rw [hd]
  congr 1
  simp only [List.flatMap_map,refine_cell_pieces,
    Partition.refine,List.map_flatMap]

theorem pop_cell_pieces [DecidableEq α] (v : α) (t : Nat) (C : List α) (hv : v ∈ C) :
    pieces (pop v t (.cell C)) = [.done v t] ++ (Partition.nonempty (C.erase v)).map Tree.cell := by
  by_cases he : C.erase v = [] <;> simp [pop,hv,he,pieces,Partition.nonempty]

theorem pop_serial [DecidableEq α] (h : Tree α) (stamps : List (α × Nat)) (v : α) (t : Nat)
    (hs : Serial h stamps) (hn : (vertices h).Nodup) (hv : Partition.Front v (fringe h)) :
    Serial (pop v t h) (stamps ++ [(v,t)]) := by
  obtain ⟨C,rest,hfr,hvc⟩ := hv
  have hfn := (fringe_sublist h).nodup hn
  rw [hfr,List.flatten_cons] at hfn
  have hd : ∀ D ∈ rest, v ∉ D := by
    intro D hD hvD
    exact (List.nodup_append.mp hfn).2.2 v hvc v (List.mem_flatten.mpr ⟨D,hD,hvD⟩) rfl
  have hne : ∀ D ∈ rest, D ≠ [] := by
    intro D hD
    exact fringe_cells_nonempty h D (by rw [hfr]; simp [hD])
  have hselected : (selected stamps).flatMap (fun z => pieces (pop v t z)) = selected stamps := by
    clear hs
    induction stamps with
    | nil => rfl
    | cons z zs ih => simpa [selected,pop,pieces] using congrArg (List.cons (.done z.1 z.2)) ih
  have hrest : (rest.map Tree.cell).flatMap (fun z => pieces (pop v t z)) = rest.map Tree.cell := by
    simp only [List.flatMap_map]
    calc
      _ = rest.flatMap (fun D => pieces (.cell D)) := by
        apply congrArg List.flatten
        apply List.map_congr_left
        intro D hD
        simp only [pop,ite_eq_right (hd D hD)]
      _ = _ := open_pieces rest hne
  have hnew : ∀ D ∈ Partition.nonempty (C.erase v) ++ rest, D ≠ [] := by
    intro D hD
    rcases List.mem_append.mp hD with hD | hD
    · by_cases he : C.erase v = []
      · simp [Partition.nonempty,he] at hD
      · have hh : D = C.erase v := by simpa [Partition.nonempty,he] using hD
        exact hh.symm ▸ he
    · exact hne D hD
  apply serial_of_pieces _ _ (Partition.nonempty (C.erase v) ++ rest) hnew
  change pieces h = selected stamps ++ (fringe h).map Tree.cell at hs
  rw [pieces_pop,hs,hfr,List.flatMap_append,List.map_cons,List.flatMap_cons,
    hselected,pop_cell_pieces v t C hvc,hrest]
  simp [selected,List.map_append,List.append_assoc]

theorem step_serial [DecidableEq α] (E : α → α → Bool) (h : Tree α)
    (stamps : List (α × Nat)) (v : α) (t : Nat) (hs : Serial h stamps)
    (hn : (vertices h).Nodup) (hv : Partition.Front v (fringe h)) :
    Serial (step E v t h) (stamps ++ [(v,t)]) :=
  refine_serial _ _ v t (E v) (pop_serial h stamps v t hs hn hv)

def stamp : Nat → List α → List (α × Nat)
  | _, [] => []
  | t, v :: vs => (v,t) :: stamp (t+1) vs

theorem run_serial [DecidableEq α] (E : α → α → Bool) (r : α) (seen vs : List α)
    (h : Tree α) (stamps : List (α × Nat)) (t : Nat) (hs : Serial h stamps)
    (hn : (vertices h).Nodup) (hv : Execution.Valid E r seen t vs h) :
    Serial (run E t vs h) (stamps ++ stamp t vs) := by
  induction vs generalizing h stamps seen t with
  | nil => simpa [run,stamp] using hs
  | cons v vs ih =>
    have hs' := step_serial E h stamps v t hs hn hv.1
    have hn' := (step_vertices E v t h).symm.nodup hn
    simpa only [run,stamp,List.append_assoc,List.singleton_append] using
      ih (seen ++ [v]) (step E v t h) (stamps ++ [(v,t)]) (t+1) hs' hn' hv.2.2

theorem initial_serial [DecidableEq α] (r : α) (V : List α) : Serial (initial r V) [] := by
  unfold initial; split
  · simp [Serial,selected,pieces,fringe]
  · rename_i he
    simp only [Serial,selected,List.map_nil,List.nil_append,pieces,fringe,
      List.cons_ne_self,ite_false,ite_eq_right he,List.map_append,List.map_cons,List.map_nil]

theorem recorded_serial [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 order (initial r V)) :
    Serial (run E 1 order (initial r V)) (stamp 1 order) := by
  simpa only [List.nil_append] using
    run_serial E r [] order (initial r V) [] 1 (initial_serial r V) (initial_sound r V hr hn).2 hv

inductive Related : List (Tree α) → List (Tree α) → Prop
  | nil : Related [] []
  | cons {a b as bs} : Equiv a b → Related as bs → Related (a::as) (b::bs)

theorem related_append {a b c d : List (Tree α)} (h : Related a b) (h' : Related c d) :
    Related (a++c) (b++d) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he ih

theorem pieces_equiv {h h' : Tree α} (he : Equiv h h') : Related (pieces h) (pieces h') := by
  induction he with
  | @cell C D hp =>
    have hh := perm_nil_iff hp
    by_cases hc : C = []
    · have hd := hh.mp hc; simpa [pieces,hc,hd] using (Related.nil : Related ([] : List (Tree α)) [])
    · have hd : D ≠ [] := fun he => hc (hh.mpr he)
      simpa [pieces,hc,hd] using (Related.cons (Equiv.cell hp) Related.nil)
  | done v t => exact .cons (.done v t) .nil
  | branch _ _ ihl ihr => exact related_append ihl ihr

theorem pull_open (a : List (Tree α)) (Q : List (List α))
    (hn : ∀ C ∈ Q, C ≠ []) (he : Related a (Q.map Tree.cell)) :
    ∃ Q' : List (List α), a = Q'.map Tree.cell ∧ ∀ C ∈ Q', C ≠ [] := by
  induction Q generalizing a with
  | nil => cases he; exact ⟨[],rfl,by simp⟩
  | cons C Q ih =>
    cases he with
    | cons hc hrest =>
      cases hc with
      | @cell D _ hp =>
        obtain ⟨Q',hq,hnq⟩ := ih _ (fun C hC => hn C (by simp [hC])) hrest
        refine ⟨D::Q',by simp [hq],?_⟩
        intro A hA
        rcases List.mem_cons.mp hA with he | hm
        · subst A
          exact fun he => (hn C (by simp)) ((perm_nil_iff hp).mp he)
        · exact hnq A hm

theorem pull_selected (a : List (Tree α)) (stamps : List (α × Nat)) (Q : List (List α))
    (hn : ∀ C ∈ Q, C ≠ []) (he : Related a (selected stamps ++ Q.map Tree.cell)) :
    ∃ Q' : List (List α), a = selected stamps ++ Q'.map Tree.cell ∧ ∀ C ∈ Q', C ≠ [] := by
  induction stamps generalizing a with
  | nil => exact pull_open a Q hn he
  | cons z zs ih =>
    cases he with
    | cons hz hrest =>
      cases hz with
      | done _ _ =>
        obtain ⟨Q',hq,hnq⟩ := ih _ hrest
        exact ⟨Q',by simpa only [selected,List.map_cons,List.cons_append] using congrArg (List.cons _) hq,hnq⟩

theorem serial_equiv (h h' : Tree α) (stamps : List (α × Nat))
    (he : Equiv h h') (hs : Serial h' stamps) : Serial h stamps := by
  have hp := pieces_equiv he
  rw [hs] at hp
  obtain ⟨Q,hQ,hnQ⟩ := pull_selected _ stamps (fringe h') (fringe_cells_nonempty h') hp
  exact serial_of_pieces h stamps Q hnQ hQ

def liveVertices (T : Nat) : Tree α → List α
  | .cell C => C
  | .done v t => if T < t then [v] else []
  | .branch _ _ _ l r => liveVertices T l ++ liveVertices T r

theorem liveLeaves_vertices (T : Nat) (h : Tree α) (i : Nat) :
    (liveLeaves T h i).map Prod.fst = liveVertices T h := by
  induction h generalizing i with
  | cell C => simp [liveLeaves,liveVertices,List.map_map,Function.comp_def]
  | done v t => simp only [liveLeaves,liveVertices]; split <;> rfl
  | branch _ _ _ _ _ ihl ihr => simp only [liveLeaves,liveVertices,List.map_append,ihl,ihr]

theorem pieces_liveVertices (T : Nat) (h : Tree α) :
    (pieces h).flatMap (liveVertices T) = liveVertices T h := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [pieces,liveVertices,he]
  | done v t => simp [pieces,liveVertices]
  | branch _ _ _ _ _ ihl ihr => simp only [pieces,List.flatMap_append,ihl,ihr,liveVertices]

theorem serial_live (T : Nat) (h : Tree α) (stamps : List (α × Nat)) (hs : Serial h stamps) :
    liveVertices T h = (stamps.filter (fun z => decide (T < z.2))).map Prod.fst ++ (fringe h).flatten := by
  rw [← pieces_liveVertices T h,hs,List.flatMap_append]
  have hh : (selected stamps).flatMap (liveVertices T) =
      (stamps.filter (fun z => decide (T < z.2))).map Prod.fst := by
    clear hs
    induction stamps with
    | nil => rfl
    | cons z zs ih =>
      by_cases hz : T < z.2 <;> simp [selected,liveVertices,hz,selected] at ih ⊢ <;> exact ih
  rw [hh]
  simp only [List.flatMap_map,liveVertices]
  rw [List.flatMap_id']

theorem stamp_append (t : Nat) (pre suffix : List α) :
    stamp t (pre ++ suffix) = stamp t pre ++ stamp (t+pre.length) suffix := by
  induction pre generalizing t with
  | nil => simp [stamp]
  | cons v vs ih => simp [stamp,ih,Nat.add_comm,Nat.add_left_comm]

theorem stamp_vertices (t : Nat) (vs : List α) : (stamp t vs).map Prod.fst = vs := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih => simp [stamp,ih]

theorem stamp_range (t : Nat) (vs : List α) (z : α × Nat) (hz : z ∈ stamp t vs) :
    t ≤ z.2 ∧ z.2 < t+vs.length := by
  induction vs generalizing t with
  | nil => simp [stamp] at hz
  | cons v vs ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z; simp
    · have hh := ih (t+1) hm; simp only [List.length_cons]; omega

theorem stamp_after_prefix (pre suffix : List α) :
    ((stamp 1 (pre++suffix)).filter (fun z => decide (pre.length < z.2))).map Prod.fst = suffix := by
  rw [stamp_append,List.filter_append,List.map_append]
  have hp : (stamp 1 pre).filter (fun z => decide (pre.length < z.2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    have hh := stamp_range 1 pre z hz
    simp; omega
  have hs : (stamp (1+pre.length) suffix).filter (fun z => decide (pre.length < z.2)) =
      stamp (1+pre.length) suffix := by
    apply List.filter_eq_self.mpr
    intro z hz
    have hh := stamp_range (1+pre.length) suffix z hz
    simp; omega
  simp only [hp,hs,List.map_nil,List.nil_append,stamp_vertices]

/-- Ordered suffix-plus-live-residue inputs are derived from legal
recording, including any within-cell permutation in the stored history. -/
theorem stored_live_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre suffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre++suffix) (initial r V))
    (he : Equiv stored (run E 1 (pre++suffix) (initial r V))) :
    (liveLeaves pre.length stored 1).map Prod.fst = suffix ++ (fringe stored).flatten := by
  have hs := serial_equiv stored _ (stamp 1 (pre++suffix)) he (recorded_serial E r V _ hr hn hv)
  rw [liveLeaves_vertices,serial_live pre.length stored _ hs,stamp_after_prefix]

theorem stored_ordered_targets [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre suffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre++suffix) (initial r V))
    (he : Equiv stored (run E 1 (pre++suffix) (initial r V))) :
    FringeGrouping.labels pre.length stored (attach stored (suffix ++ (fringe stored).flatten)) =
      cutLabels pre.length stored 1 := by
  have hnodup := he.vertices.symm.nodup (run_sound E 1 (pre++suffix) _ (initial_sound r V hr hn)).2
  rw [← stored_live_order E r V pre suffix stored hr hn hv he,attach_live pre.length stored hnodup,
    FringeGrouping.labels_correct,certificate_cut_targets]
  exact (chronological_equiv _ _ he 0).mpr (recorded_chronological E r V _)

end DynamicLexBFS.HistoryLinear
