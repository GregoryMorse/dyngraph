module
public import CollapseMaps
public import RecordedSupport

@[expose] public section

/-! The pending certificate view used during boundary construction. It
contains real node/index stores and counters, but no rebuilt partition.
Cell contents below are ghost specifications for the held fringe groups.
The complete joint state is obtained only after partition construction. -/
namespace DynamicLexBFS.CollapseView
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  stores : CertificateReclaim.Stores α
  nextNode : Nat
  nextSlot : Nat

def certificate (state : State α) : CertificateRecord.State α :=
  CollapseStore.record state.stores state.nextNode

structure Model (state : State α) (cells : Nat → List α) (shape : Shape α) : Prop where
  stored : CertificateRecord.Valid (certificate state) shape
  footprint : CertificateFootprint.Exact (certificate state) shape
  cellMap : CertificateCellMap.Rep state.stores.cell shape
  doneMap : CertificateLeafMap.Rep state.stores.done shape
  slotsUnique : (slots shape).Nodup
  verticesUnique : (vertices (interpret cells shape)).Nodup
  positive : 0 < state.nextSlot
  slotBound : ∀ c ∈ slots shape, c < state.nextSlot
  active : ∀ c, cells c ≠ [] → c ∈ slots shape

def ofMachine (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α) : State α :=
  ⟨⟨state.certificate.heap,state.cellNode,done⟩,state.certificate.next,state.nextSlot⟩

omit [DecidableEq α] in
theorem of_machine_model (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape) :
    Model (ofMachine state done) cells shape := by
  exact ⟨hm.certificate,hm.footprint,hm.cellMap,hd,hm.slotsUnique,hm.verticesUnique,
    hm.positive,hm.slotBound,fun c hc => hm.active c ((hm.partition.live c).mp hc)⟩

def collapse (state : State α) (target : Nat) : State α × Nat :=
  let out := CertificateCollapse.collapse state.nextNode target state.nextSlot state.stores
  (⟨out.1,state.nextNode,state.nextSlot+1⟩,out.2+3)

def collapseCells (cells : Nat → List α) (shape : Shape α) (fresh : Nat) (C : List α) : Nat → List α :=
  fun c => if c = fresh then C else if c ∈ slots shape then [] else cells c

omit [DecidableEq α] in
theorem cells_frame (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (fresh : Nat) (C : List α)
    (hu : (slots (plug ctx shape)).Nodup) (hf : fresh ∉ slots (plug ctx shape)) :
    ∀ c ∈ outsideSlots ctx, collapseCells cells shape fresh C c = cells c := by
  have hsep := (List.nodup_append.mp ((slots_plug ctx shape).nodup hu)).2.2
  intro c hc
  have hcf : c ≠ fresh := fun he => hf ((mem_slots_plug ctx shape fresh).mpr (Or.inl (he ▸ hc)))
  have hcs : c ∉ slots shape := fun hm => hsep c hc c hm rfl
  simp [collapseCells,hcf,hcs]

omit [DecidableEq α] in
theorem collapse_vertices (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (fresh : Nat)
    (C : List α) (hu : (slots (plug ctx shape)).Nodup) (hf : fresh ∉ slots (plug ctx shape))
    (hp : C.Perm (vertices (interpret cells shape))) :
    (vertices (interpret (collapseCells cells shape fresh C) (plug ctx (.cell (root shape) fresh)))).Perm
      (vertices (interpret cells (plug ctx shape))) := by
  rw [interpret_plug,interpret_plug cells ctx shape]
  have hc : interpret (collapseCells cells shape fresh C) (.cell (root shape) fresh) = .cell C := by
    simp [interpret,collapseCells]
  rw [hc,fill_frame cells _ ctx _ (cells_frame cells ctx shape fresh C hu hf)]
  exact CertificateMachine.fill_vertices_perm cells ctx (interpret cells shape) (.cell C) hp

theorem collapse_correct_cost (state : State α) (cells : Nat → List α) (ctx : Context α)
    (shape : Shape α) (C : List α) (hm : Model state cells (plug ctx shape))
    (hp : C.Perm (vertices (interpret cells shape))) :
    Model (collapse state (root shape)).1 (collapseCells cells shape state.nextSlot C)
      (plug ctx (.cell (root shape) state.nextSlot)) ∧
    (collapse state (root shape)).2 ≤ 4 * (handles shape).length + 7 := by
  have hf : state.nextSlot ∉ slots (plug ctx shape) := by
    intro hc
    have h := hm.slotBound state.nextSlot hc
    omega
  have hstore := CollapseStore.collapse_valid_exact state.stores state.nextNode ctx shape state.nextSlot
    hm.stored hm.footprint
  have hvertices := collapse_vertices cells ctx shape state.nextSlot C hm.slotsUnique hf hp
  refine ⟨⟨hstore.1,hstore.2.1,?_,?_,?_,hvertices.symm.nodup hm.verticesUnique,?_,?_,?_⟩,?_⟩
  · exact CollapseMaps.collapse_cell_map state.stores state.nextNode ctx shape state.nextSlot
      hm.stored hm.cellMap hm.slotsUnique hf
  · exact CollapseMaps.collapse_done_map state.stores state.nextNode cells ctx shape state.nextSlot
      hm.stored hm.doneMap hm.verticesUnique
  · exact CollapseMaps.collapse_slots_unique ctx shape state.nextSlot hm.slotsUnique hf
  · change 0 < state.nextSlot+1
    omega
  · intro c hc
    change c < state.nextSlot+1
    rcases (mem_slots_plug ctx _ c).mp hc with hout | hcell
    · have h := hm.slotBound c ((mem_slots_plug ctx shape c).mpr (Or.inl hout))
      omega
    · have he : c = state.nextSlot := List.mem_singleton.mp hcell
      omega
  · intro c hc
    by_cases hcf : c = state.nextSlot
    · apply (mem_slots_plug ctx _ c).mpr
      exact Or.inr (by simp [slots,hcf])
    · by_cases hcs : c ∈ slots shape
      · simp [collapseCells,hcf,hcs] at hc
      · have hold := hm.active c (by simpa [collapseCells,hcf,hcs] using hc)
        rcases (mem_slots_plug ctx shape c).mp hold with hout | hlocal
        · exact (mem_slots_plug ctx _ c).mpr (Or.inl hout)
        · exact False.elim (hcs hlocal)
  · change (CertificateCollapse.collapse state.nextNode (root shape) state.nextSlot state.stores).2+3 ≤ _
    have h := hstore.2.2
    omega

def join (state : State α) (partition : IndexedRefinement.State α) : CertificateMachine.State α :=
  ⟨partition,certificate state,state.stores.cell,state.nextSlot⟩

omit [DecidableEq α] in
theorem join_model (state : State α) (partition : IndexedRefinement.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (hm : Model state cells shape)
    (hp : IndexedRefinement.Valid partition cells order) :
    CertificateMachine.Model (join state partition) cells order shape ∧ CertificateLeafMap.Rep state.stores.done shape := by
  exact ⟨⟨hp,hm.stored,hm.footprint,hm.cellMap,hm.slotsUnique,hm.verticesUnique,hm.positive,
    hm.slotBound,fun c hc => hm.active c ((hp.live c).mpr hc)⟩,hm.doneMap⟩

end DynamicLexBFS.CollapseView
