module
public import CertificateCellMap
public import NeighborSweep

@[expose] public section


/-! Join the indexed partition, persistent certificate and cell-node map.
The next-slot invariant includes empty certificate leaves. The computed
split looks up its target through the map, then mutates both structures
and that map. Ghost shapes and contexts are not executable state fields. -/
namespace DynamicLexBFS.CertificateMachine
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  partition : IndexedRefinement.State α
  certificate : CertificateRecord.State α
  cellNode : CertificateCellMap.Map
  nextSlot : Nat

structure Model (state : State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α) : Prop where
  partition : IndexedRefinement.Valid state.partition cells order
  certificate : CertificateRecord.Valid state.certificate shape
  footprint : CertificateFootprint.Exact state.certificate shape
  cellMap : CertificateCellMap.Rep state.cellNode shape
  slotsUnique : (slots shape).Nodup
  verticesUnique : (vertices (interpret cells shape)).Nodup
  positive : 0 < state.nextSlot
  slotBound : ∀ c ∈ slots shape, c < state.nextSlot
  active : ∀ c ∈ order, c ∈ slots shape

omit [DecidableEq α] in
theorem fill_vertices_perm (cells : Nat → List α) (ctx : Context α) (old new : Tree α)
    (he : (vertices new).Perm (vertices old)) :
    (vertices (fill cells ctx new)).Perm (vertices (fill cells ctx old)) := by
  induction ctx with
  | hole => exact he
  | left _ _ _ _ _ ih => exact ih.append_right _
  | right _ _ _ _ _ ih => exact ih.append_left _

omit [DecidableEq α] in
theorem hit_slots_include (ctx : Context α) (target source fresh next : Nat) (pivot : α) (time : Nat)
    (c : Nat) (hc : c ∈ slots (plug ctx (.cell target source))) :
    c ∈ slots (plug ctx (CertificateRecord.forkShape target next (.hit pivot) time
      (.cell fresh) (.cell source))) := by
  rw [mem_slots_plug] at hc ⊢
  rcases hc with ho | hs
  · exact Or.inl ho
  · have he : c = source := List.mem_singleton.mp hs
    exact Or.inr (by simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots,he])

omit [DecidableEq α] in
theorem split_order_subset (pre post : List Nat) (source fresh : Nat) (miss : List α)
    (c : Nat) (hc : c ∈ IndexedRefinement.orderSpec pre post source fresh miss) :
    c = fresh ∨ c ∈ pre ++ source :: post := by
  unfold IndexedRefinement.orderSpec at hc
  rcases List.mem_append.mp hc with hp | hr
  · exact Or.inr (List.mem_append_left _ hp)
  · rcases List.mem_cons.mp hr with he | hr
    · exact Or.inl he
    · split at hr
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
      · exact Or.inr (List.mem_append_right _ hr)

def split (state : State α) (source : Nat) (hits : List α) (pivot : α) (time : Nat) : State α × Nat :=
  let target := (state.cellNode source).getD 0
  let edited := CertificateHit.split state.partition state.certificate target source state.nextSlot hits pivot time
  (⟨edited.1,edited.2.1,
    CertificateCellMap.hitMap state.cellNode source state.nextSlot state.certificate.next,
    state.nextSlot+1⟩,edited.2.2+6)

theorem split_projection (state : State α) (source : Nat) (hits : List α) (pivot : α) (time : Nat) :
    (split state source hits pivot time).1.partition =
      (IndexedRefinement.split state.partition source state.nextSlot hits).1 ∧
    (split state source hits pivot time).1.nextSlot = state.nextSlot+1 := by
  exact ⟨rfl,rfl⟩

/-- The old map locates the real edited leaf. The resulting map, whole
stored certificate, allocation footprint, partition and freshness are
all proved correct for this same computed split. -/
theorem split_correct_cost (state : State α) (cells : Nat → List α) (pre post : List Nat)
    (source : Nat) (shape : Shape α) (hits : List α) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : Model state cells (pre ++ source :: post) shape)
    (hh : hits.Nodup) (hne : hits ≠ [])
    (hmatch : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    ∃ target ctx, state.cellNode source = some target ∧ shape = plug ctx (.cell target source) ∧
      Model (split state source hits pivot time).1
        (IndexedCells.batchMembers cells source state.nextSlot hits)
        (IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits))
        (plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
          (.cell state.nextSlot) (.cell source))) ∧
      Equiv (interpret (IndexedCells.batchMembers cells source state.nextSlot hits)
        (plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
          (.cell state.nextSlot) (.cell source))))
        (fill cells ctx (History.refine pivot time A (.cell (cells source)))) ∧
      (split state source hits pivot time).2 ≤ 12 * hits.length + 25 := by
  have hsource := hm.active source (by simp)
  obtain ⟨target,ctx,hlookup,hshape⟩ :=
    CertificateCellMap.lookup_context state.cellNode shape source hm.cellMap hsource
  subst shape
  have hfresh : state.nextSlot ∉ slots (plug ctx (.cell target source)) := by
    intro hc
    have hb := hm.slotBound state.nextSlot hc
    omega
  have hf : state.nextSlot ∉ 0 :: (pre ++ source :: post) := by
    intro hc
    rcases List.mem_cons.mp hc with he | ho
    · have hp := hm.positive
      omega
    · exact hfresh (hm.active state.nextSlot ho)
  have hsplit := CertificateHit.split_correct_cost state.partition state.certificate cells ctx
    target source state.nextSlot pre post hits pivot time A hm.partition hf hm.certificate
    hm.slotsUnique hfresh hh hne hmatch
  have hhistory := hsplit.2.2.2.1
  have hvertices := hhistory.vertices
  have hlocal := History.refine_vertices pivot time A (.cell (cells source))
  have hwhole := fill_vertices_perm cells ctx (.cell (cells source)) _ hlocal
  have hback : (vertices (interpret (IndexedCells.batchMembers cells source state.nextSlot hits)
      (plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
        (.cell state.nextSlot) (.cell source))))).Perm
      (vertices (interpret cells (plug ctx (.cell target source)))) := by
    rw [interpret_plug cells]
    exact hvertices.trans hwhole
  have hmodel : Model (split state source hits pivot time).1
      (IndexedCells.batchMembers cells source state.nextSlot hits)
      (IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits))
      (plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
        (.cell state.nextSlot) (.cell source))) := by
    simp only [split,hlookup,Option.getD_some]
    refine ⟨hsplit.1,hsplit.2.1,?_,?_,hsplit.2.2.1,hback.symm.nodup hm.verticesUnique,?_,?_,?_⟩
    · exact CertificateFootprint.fork_exact state.certificate ctx target source (.hit pivot) time
        (.cell state.nextSlot) (.cell source) hm.certificate hm.footprint
    · exact CertificateCellMap.hit_rep state.cellNode ctx target source state.nextSlot
        state.certificate.next pivot time hm.cellMap hm.slotsUnique hfresh
    · change 0 < state.nextSlot+1
      omega
    · exact CertificateCellMap.hit_bound ctx target source state.nextSlot state.certificate.next pivot time
        hm.slotBound
    · intro c hc
      rcases split_order_subset pre post source state.nextSlot _ c hc with he | ho
      · subst c
        apply (mem_slots_plug ctx _ state.nextSlot).mpr
        exact Or.inr (by simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots])
      · exact hit_slots_include ctx target source state.nextSlot state.certificate.next pivot time c (hm.active c ho)
  refine ⟨target,ctx,hlookup,rfl,hmodel,hhistory,?_⟩
  simp only [split,hlookup,Option.getD_some]
  have hc := hsplit.2.2.2.2
  omega

def singleCells (C : List α) : Nat → List α := fun c => if c = 1 then C else []

def single (C : List α) : State α × Nat :=
  let seeded := IndexedSeed.seed [C]
  (⟨seeded.1,CertificateRecord.initial 1,CertificateCellMap.initial 1,2⟩,seeded.2.2+4)

/-- Construct a jointly represented nonempty cell from its members. Root
isolation and restored multi-cell initialization are further procedures. -/
theorem single_correct_cost (C : List α) (hn : C.Nodup) (hne : C ≠ []) :
    (∃ order, Model (single C).1 (singleCells C) order (.cell 1 1)) ∧
      (single C).2 ≤ 15 * C.length + 4 := by
  have hs := IndexedSeed.seed_correct_cost [C] (by simpa using hn) (by simpa using hne)
  obtain ⟨order,hpart,_,_⟩ := hs.1
  have hcells : IndexedSeed.seedCells [C] 1 (fun _ => []) = singleCells C := by
    funext c
    simp [IndexedSeed.seedCells,IndexedSeed.appendMany,singleCells]
  rw [hcells] at hpart
  refine ⟨⟨order,⟨hpart,CertificateRecord.initial_valid 1,CertificateFootprint.initial_exact 1,
    CertificateCellMap.initial_rep 1,by simp [slots],?_,?_,?_,?_⟩⟩,?_⟩
  · simpa [interpret,vertices,singleCells] using hn
  · change 0 < 2
    decide
  · intro c hc
    have he : c = 1 := List.mem_singleton.mp hc
    change c < 2
    omega
  · intro c hc
    have hnon := (hpart.live c).mpr hc
    by_cases he : c = 1
    · simp [slots,he]
    · simp [singleCells,he] at hnon
  · have hcost := hs.2.2
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hcost
    change (IndexedSeed.seed [C]).2.2 + 4 ≤ _
    omega

end DynamicLexBFS.CertificateMachine
