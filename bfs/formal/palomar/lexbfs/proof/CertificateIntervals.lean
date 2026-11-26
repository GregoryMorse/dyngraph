module
public import HistoryLinear

@[expose] public section

/-! Intervals are derived from actual certificate subtrees and legal
recording. Both the selected order and its extension by the live residue
are handled, including empty-miss and residue-only subtrees. -/
namespace DynamicLexBFS.CertificateIntervals
open History HistoryLinear CertificateIndex
variable {α : Type}

def Segment (part whole : List α) : Prop :=
  ∃ before after, whole = before ++ part ++ after

def project (includeLive : Bool) : Tree α → List α
  | .cell C => if includeLive then C else []
  | .done v _ => [v]
  | .branch _ _ _ l r => project includeLive l ++ project includeLive r

theorem project_all (h : Tree α) : project true h = vertices h := by
  induction h with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [project, vertices, ihl, ihr]

theorem node_interval (includeLive : Bool) (h : Tree α) (i p born : Nat)
    (nd : Node α) (hm : nd ∈ enumerate h i p born) :
    Segment (project includeLive nd.subtree) (project includeLive h) := by
  induction h generalizing i p born with
  | cell C =>
    have he := List.mem_singleton.mp hm
    subst nd
    exact ⟨[], [], by simp⟩
  | done v t =>
    have he := List.mem_singleton.mp hm
    subst nd
    exact ⟨[], [], by simp⟩
  | branch k t cache l r ihl ihr =>
    rcases List.mem_cons.mp hm with he | hm
    · subst nd
      exact ⟨[], [], by simp⟩
    · rcases List.mem_append.mp hm with hl | hr
      · obtain ⟨before, after, hseg⟩ := ihl (i+1) i t hl
        exact ⟨before, after ++ project includeLive r,
          by simp only [project, hseg, List.append_assoc]⟩
      · obtain ⟨before, after, hseg⟩ := ihr (i+1+Size.nodes l) i t hr
        exact ⟨project includeLive l ++ before, after,
          by simp only [project, hseg, List.append_assoc]⟩

theorem pieces_project (includeLive : Bool) (h : Tree α) :
    (pieces h).flatMap (project includeLive) = project includeLive h := by
  induction h with
  | cell C => by_cases hc : C = [] <;> cases includeLive <;> simp [pieces, project, hc]
  | done v t => simp [pieces, project]
  | branch _ _ _ _ _ ihl ihr => simp only [pieces, List.flatMap_append, ihl, ihr, project]

theorem selected_project (includeLive : Bool) (stamps : List (α × Nat)) :
    (selected stamps).flatMap (project includeLive) = stamps.map Prod.fst := by
  induction stamps with
  | nil => rfl
  | cons z zs ih => simp [selected, project, selected] at ih ⊢; exact ih

theorem cells_project (includeLive : Bool) (cells : List (List α)) :
    (cells.map Tree.cell).flatMap (project includeLive) =
      if includeLive then cells.flatten else [] := by
  induction cells with
  | nil => cases includeLive <;> rfl
  | cons C cs ih => cases includeLive <;> simp_all [project]

theorem serial_project (includeLive : Bool) (h : Tree α) (stamps : List (α × Nat))
    (hs : Serial h stamps) :
    project includeLive h = stamps.map Prod.fst ++
      if includeLive then (fringe h).flatten else [] := by
  rw [← pieces_project includeLive h, hs, List.flatMap_append,
    selected_project, cells_project]

/-- A legal stored execution, rather than an assumed leaf ordering,
determines the selected and extended orders. -/
theorem stored_orders [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α)
    (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    project false stored = order ∧ vertices stored = order ++ (fringe stored).flatten := by
  have hs := serial_equiv stored _ (stamp 1 order) he (recorded_serial E r V order hr hn hv)
  constructor
  · simpa only [Bool.false_eq_true, ite_false, List.append_nil, stamp_vertices] using
      serial_project false stored (stamp 1 order) hs
  · simpa only [project_all, ite_true, stamp_vertices] using
      serial_project true stored (stamp 1 order) hs

/-- The interval clauses of manuscript lem:cells, for EVERY actual indexed
node. Empty and residue-only subtrees project to the empty segment. -/
theorem stored_node_intervals [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V)))
    (nd : Node α) (hm : nd ∈ enumerate stored 1 0 0) :
    Segment (project false nd.subtree) order ∧
    Segment (vertices nd.subtree) (order ++ (fringe stored).flatten) := by
  have ho := stored_orders E r V order stored hr hn hv he
  constructor
  · simpa only [ho.1] using node_interval false stored 1 0 0 nd hm
  · simpa only [project_all, ho.2] using node_interval true stored 1 0 0 nd hm

def Classified (P : α → Bool) : Tree α → Prop
  | .cell C => ∀ v ∈ C, P v = false
  | .done v _ => P v = true
  | .branch _ _ _ l r => Classified P l ∧ Classified P r

theorem classified_of_lists (P : α → Bool) (h : Tree α)
    (hp : ∀ v ∈ project false h, P v = true)
    (hl : ∀ v ∈ (fringe h).flatten, P v = false) : Classified P h := by
  induction h with
  | cell C =>
    have hf : (fringe (.cell C)).flatten = C := by
      by_cases he : C = [] <;> simp [fringe, he]
    exact fun v hv => hl v (hf.symm ▸ hv)
  | done v t => exact hp v (by simp [project])
  | branch _ _ _ l r ihl ihr =>
    refine ⟨ihl ?_ ?_, ihr ?_ ?_⟩
    · intro v hv; exact hp v (List.mem_append_left _ hv)
    · intro v hv; apply hl v
      simpa only [fringe, List.flatten_append] using List.mem_append_left ((fringe r).flatten) hv
    · intro v hv; exact hp v (List.mem_append_right _ hv)
    · intro v hv; apply hl v
      simpa only [fringe, List.flatten_append] using List.mem_append_right ((fringe l).flatten) hv

theorem classified_node (P : α → Bool) (h : Tree α) (i p born : Nat)
    (nd : Node α) (hm : nd ∈ enumerate h i p born) (hc : Classified P h) :
    Classified P nd.subtree := by
  induction h generalizing i p born with
  | cell C => have he := List.mem_singleton.mp hm; subst nd; exact hc
  | done v t => have he := List.mem_singleton.mp hm; subst nd; exact hc
  | branch _ t _ l r ihl ihr =>
    rcases List.mem_cons.mp hm with he | hm
    · subst nd; exact hc
    · rcases List.mem_append.mp hm with hl | hr
      · exact ihl (i+1) i t hl hc.1
      · exact ihr (i+1+Size.nodes l) i t hr hc.2

theorem classified_filter (P : α → Bool) (h : Tree α) (hc : Classified P h) :
    (vertices h).filter P = project false h := by
  induction h with
  | cell C =>
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp only [hc v hv, Bool.false_eq_true, not_false_eq_true]
  | done v t => simp [vertices, project, show P v = true from hc]
  | branch _ _ _ _ _ ihl ihr => simp only [vertices, List.filter_append, ihl hc.1, ihr hc.2, project]

/-- In a complete recording, the selected leaves of any subtree are
exactly its reachable vertices. Thus the preceding intervals have the
manuscript's graph-reachability meaning, not merely a tag-based meaning. -/
theorem stored_reachable_projection [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V)))
    (nd : Node α) (hm : nd ∈ enumerate stored 1 0 0) :
    ∀ v ∈ vertices nd.subtree,
      v ∈ project false nd.subtree ↔ Completion.Reachable E r v := by
  have hs := stored_orders E r V order stored hr hn ho.2.2.2 he
  have hu := he.vertices.symm.nodup (run_sound E 1 order _ (Size.initial_sound r V hr hn)).2
  rw [hs.2] at hu
  have hc : Classified (fun v => order.contains v) stored := by
    apply classified_of_lists
    · intro v hv
      simpa only [hs.1, List.contains_iff_mem] using hv
    · intro v hv
      have hnot : v ∉ order := fun hv' => (List.nodup_append.mp hu).2.2 v hv' v hv rfl
      simp [hnot]
  have hf := classified_filter _ nd.subtree (classified_node _ stored 1 0 0 nd hm hc)
  intro v hv
  rw [← hf, List.mem_filter]
  simp only [hv, true_and, List.contains_iff_mem]
  exact (ho.2.2.1 v).symm

end DynamicLexBFS.CertificateIntervals
