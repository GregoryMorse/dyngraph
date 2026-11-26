module
public import CollapseStore

@[expose] public section

/-! The actual collapse preserves exact cell-node and completed-leaf
indices for the whole tree. Freshness covers retained empty leaves, and
vertex uniqueness prevents clearing an unrelated completed-vertex entry. -/
namespace DynamicLexBFS.CollapseMaps
open History CertificateHeap CertificateContext CertificateReclaim CollapseStore
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem row_slot (shape : Shape α) (c i : Nat) (hr : (c,i) ∈ CertificateCellMap.rows shape) :
    c ∈ slots shape := by
  rw [← CertificateCellMap.rows_slots]
  exact List.mem_map.mpr ⟨(c,i),hr,rfl⟩

omit [DecidableEq α] in
theorem done_member (cells : Nat → List α) (shape : Shape α) (v : α)
    (hv : v ∈ doneVertices shape) : v ∈ vertices (interpret cells shape) := by
  obtain ⟨pair,hp,he⟩ := List.mem_map.mp hv
  have h := CertificateLeafMap.row_vertex cells shape pair.1 pair.2 hp
  simpa only [he] using h

theorem collapse_cell_map (stores : Stores α) (next : Nat) (ctx : Context α) (shape : Shape α)
    (fresh : Nat) (hv : CertificateRecord.Valid (CollapseStore.record stores next) (plug ctx shape))
    (hm : CertificateCellMap.Rep stores.cell (plug ctx shape))
    (hu : (slots (plug ctx shape)).Nodup) (hfresh : fresh ∉ slots (plug ctx shape)) :
    CertificateCellMap.Rep (CertificateCollapse.collapse next (root shape) fresh stores).1.cell
      (plug ctx (.cell (root shape) fresh)) := by
  have hat := rep_at stores.heap 0 0 ctx shape hv.stored
  have hfields := CertificateCollapse.collapse_correct_cost stores shape
    (boundary ctx 0 0).1 (boundary ctx 0 0).2 next fresh hat
    (inside_unique ctx shape hv.unique) (stored_depth stores next ctx shape hv)
  have hsep := (List.nodup_append.mp ((slots_plug ctx shape).nodup hu)).2.2
  have hfout : fresh ∉ outsideSlots ctx :=
    fun hf => hfresh ((mem_slots_plug ctx shape fresh).mpr (Or.inl hf))
  intro c i
  rw [hfields.2.1,CertificateCellMap.rows_plug]
  by_cases hcf : c = fresh
  · subst c
    simp [CertificateCellMap.rows,CertificateCellMap.outside_absent ctx fresh hfout i]
    omega
  · by_cases hc : c ∈ slots shape
    · have hout : c ∉ outsideSlots ctx := fun hm => hsep c hm c hc rfl
      simp [hcf,hc,CertificateCellMap.rows,CertificateCellMap.outside_absent ctx c hout i]
    · have ha : (c,i) ∉ CertificateCellMap.rows shape := fun hr => hc (row_slot shape c i hr)
      have hold := hm c i
      rw [CertificateCellMap.rows_plug] at hold
      simpa [hcf,hc,CertificateCellMap.rows,ha] using hold

theorem collapse_done_map (stores : Stores α) (next : Nat) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (fresh : Nat)
    (hv : CertificateRecord.Valid (CollapseStore.record stores next) (plug ctx shape))
    (hm : CertificateLeafMap.Rep stores.done (plug ctx shape))
    (hu : (vertices (interpret cells (plug ctx shape))).Nodup) :
    CertificateLeafMap.Rep (CertificateCollapse.collapse next (root shape) fresh stores).1.done
      (plug ctx (.cell (root shape) fresh)) := by
  have hat := rep_at stores.heap 0 0 ctx shape hv.stored
  have hfields := CertificateCollapse.collapse_correct_cost stores shape
    (boundary ctx 0 0).1 (boundary ctx 0 0).2 next fresh hat
    (inside_unique ctx shape hv.unique) (stored_depth stores next ctx shape hv)
  rw [interpret_plug] at hu
  have hsep := (List.nodup_append.mp ((vertices_fill cells ctx (interpret cells shape)).nodup hu)).2.2
  intro v i
  rw [hfields.2.2.1,CertificateLeafMap.rows_plug]
  by_cases hvd : v ∈ doneVertices shape
  · have hvl := done_member cells shape v hvd
    have hout : (v,i) ∉ CertificateLeafMap.outsideRows ctx := by
      intro hr
      exact hsep v (CertificateLeafMap.outside_row_vertex cells ctx v i hr) v hvl rfl
    simp [hvd,CertificateLeafMap.rows,hout]
  · have ha : (v,i) ∉ CertificateLeafMap.rows shape :=
      fun hr => hvd (List.mem_map.mpr ⟨(v,i),hr,rfl⟩)
    have hold := hm v i
    rw [CertificateLeafMap.rows_plug] at hold
    simpa [hvd,CertificateLeafMap.rows,ha] using hold

omit [DecidableEq α] in
theorem collapse_slots_unique (ctx : Context α) (shape : Shape α) (fresh : Nat)
    (hu : (slots (plug ctx shape)).Nodup) (hf : fresh ∉ slots (plug ctx shape)) :
    (slots (plug ctx (.cell (root shape) fresh))).Nodup := by
  apply slots_nodup_replace ctx shape (.cell (root shape) fresh) hu (by simp [slots])
  intro c hc ho
  have he : c = fresh := List.mem_singleton.mp hc
  exact hf ((mem_slots_plug ctx shape fresh).mpr (Or.inl (he ▸ ho)))

end DynamicLexBFS.CollapseMaps
