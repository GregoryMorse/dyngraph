module
public import PaperWholeSpaceSweepPrefix
public import PaperWholeSpaceSplitMember

@[expose] public section

/-! S04.space. The completed sweep prefixes preserve the registered vertex
universe and their actual canonical member keys. Combine the previously
checked outer and certificate fields with those member and owner records. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperMachineWord PaperWholeSpaceFieldSupport PaperWholeSpaceMemberInventory

theorem pending_vertices (cells : Nat → List Nat) (keys : List Nat) (pivot time : Nat) (A : Nat → Bool)
    (shape : Shape Nat) :
    (History.vertices (CertificatePending.pending cells keys pivot time A shape)).Perm
      (History.vertices (interpret cells shape)) := by
  induction shape with
  | cell node slot =>
    by_cases selected : slot∈keys
    · simpa only [CertificatePending.pending,interpret,ite_eq_left selected] using
        History.refine_vertices pivot time A (.cell (cells slot))
    · simp [CertificatePending.pending,interpret,selected]
  | done => exact .refl _
  | branch _ _ _ left right ihLeft ihRight => exact ihLeft.append ihRight

theorem next_counter (groups : List (Nat × List Nat)) (pivot time : Nat) (state : CertificateMachine.State Nat) :
    (result groups pivot time state).certificate.next ≤ state.certificate.next+2*groups.length := by
  induction groups generalizing state with
  | nil => simp [result]
  | cons g tail ih =>
    obtain ⟨key,vs⟩ := g
    have stepNext := (step_counters state key vs pivot time).1
    have tailNext := ih (step state key vs pivot time)
    change (result tail pivot time (step state key vs pivot time)).certificate.next ≤
      state.certificate.next+2*(tail.length+1)
    omega

theorem loop_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (groups : List (Nat × List Nat))
    (pivot time : Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (matching : CertificateSweep.Matches cells groups A) (unique : (groups.map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (size : 7<2^bits)
    (domain : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hp : pivot<2^bits) (ht : time<2^bits)
    (hn : state.certificate.next+2*groups.length+2<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1))
    (registered : History.vertices (interpret cells shape) ⊆ vertices)
    (canonical : Canonical bits vertices records) :
    Canonical bits vertices (meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records).records := by
  suffices main : ∀ n (gs : List (Nat × List Nat)), gs.length=n →
      CertificateSweep.Matches cells gs A → (gs.map Prod.fst).Nodup →
      (∀ g ∈ gs, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v) →
      state.certificate.next+2*gs.length+2<2^bits →
      PaperMemberWordModel.Cell bits (state.nextSlot+gs.length+1) →
      Canonical bits vertices (meaning (loop width bits gs pivot time state.certificate.next state.nextSlot) c records).records by
    exact main groups.length groups rfl matching unique domain hn hs
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro gs length selected distinct codes nodes slotsFit
    rcases List.eq_nil_or_concat gs with rfl | ⟨before,g,eq⟩
    · exact canonical
    rw [List.concat_eq_append] at eq
    subst gs
    obtain ⟨source,hits⟩ := g
    let first := meaning (loop width bits before pivot time state.certificate.next state.nextSlot) c records
    let resumed := result before pivot time state
    simp only [List.length_append,List.length_singleton] at length nodes
    have shorter : before.length<n := by omega
    have firstSelected : CertificateSweep.Matches cells before A := fun g h =>
      selected g (List.mem_append_left _ h)
    rw [List.map_append] at distinct
    have firstDistinct := (List.nodup_append.mp distinct).1
    have firstDomain : ∀ g ∈ before, PaperMemberWordModel.Cell bits g.1 ∧
        ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v := fun g h => codes g (List.mem_append_left _ h)
    have firstNext : state.certificate.next+2*before.length+2<2^bits := by omega
    have firstSlot := PaperMachineWordLoop.cell_mono bits (state.nextSlot+before.length+1) _
      (by simp only [List.length_append,List.length_singleton]; omega) slotsFit
    have canonFirst := ih before.length shorter before rfl firstSelected firstDistinct firstDomain firstNext firstSlot
    obtain ⟨_,_,checked,_,_,_,_,_,_⟩ := loop_correct (width:=width) bits before pivot time records state c
      cells order shape A model firstSelected firstDistinct hm hc ho hu hw size firstDomain hp ht firstNext firstSlot
    have lastMem : (source,hits) ∈ before ++ [(source,hits)] :=
      List.mem_append_right _ List.mem_cons_self
    have live := NeighborSweep.contract_head_live state.partition cells order (before ++ [(source,hits)])
      (source,hits) model.partition (CertificateSweep.as_contract cells _ A selected) lastMem
    have belongs : hits ⊆ vertices := by
      intro v mem
      have member := (((selected (source,hits) lastMem).2.2 v).mp mem).1
      exact registered (BoundaryParent.slot_vertices cells shape source v (model.active source live) member)
    have counter : resumed.certificate.next+2<2^bits := by
      have running : resumed.certificate.next≤state.certificate.next+2*before.length :=
        next_counter before pivot time state
      omega
    have domainLast := codes (source,hits) lastMem
    have hl := PaperWholeSpaceSplitMember.installed_canonical bits vertices source hits pivot time first.records resumed
      first.cursor checked.represented checked.closed hw size domainLast.1 domainLast.2 hp ht counter belongs canonFirst
    have reply : first.answer = (resumed.certificate.next,resumed.nextSlot) := checked.answer
    have continued := (prefix_continuation (width:=width) bits before [(source,hits)] pivot time
      state.certificate.next state.nextSlot records c).2.1
    change (meaning (loop width bits (before ++ [(source,hits)]) pivot time state.certificate.next state.nextSlot) c records).records =
      (meaning (loop width bits [(source,hits)] pivot time first.answer.1 first.answer.2) first.cursor first.records).records at continued
    rw [continued,reply]
    simpa only [loop, PaperRequestBind.meaning_charge, PaperRequestBind.meaning_bind, meaning] using hl

theorem union_inventory {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape) (word : Rep bits records state)
    (wf : PaperHashHistory.WellFormed width records) (hu : NoUnused bits records)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records)
    (registered : History.vertices (interpret cells shape) ⊆ vertices) (canonical : Canonical bits vertices records) :
    ((records.map Prod.fst).filter (fun q => @decide
      (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
      (Classical.propDecidable _))).length ≤
      12 * (CertificateFootprint.allocated state.certificate).length + 3 * vertices.length + 2 := by
  let core := fun q => @decide (PaperWholeSpaceCoreInventory.Counted bits q) (Classical.propDecidable _)
  let mem := fun q => @decide (PaperWholeSpaceMemberInventory.Counted bits q) (Classical.propDecidable _)
  let combined := fun q => @decide (PaperWholeSpaceCoreInventory.Counted bits q ∨
    PaperWholeSpaceMemberInventory.Counted bits q) (Classical.propDecidable _)
  have cover : (records.map Prod.fst).filter combined ⊆
      (records.map Prod.fst).filter core ++ (records.map Prod.fst).filter mem := by
    intro q h
    obtain ⟨present,tagged⟩ := List.mem_filter.mp h
    have tag := @of_decide_eq_true
      (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
      (Classical.propDecidable _) tagged
    rcases tag with coreTag | memberTag
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨present,@decide_eq_true _ (Classical.propDecidable _) coreTag⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨present,@decide_eq_true _ (Classical.propDecidable _) memberTag⟩)
  have count := List.Nodup.length_le_of_subset (wf.1.filter combined) cover
  have coreCount := PaperWholeSpaceCoreInventory.core_records_bound bits records state cells order shape model word wf hu ho
  have memCount := records_bound bits vertices records state cells order shape word.partition.members model canonical wf
    (fun _ h => registered h)
  have live := PaperWholeSpaceCoreInventory.live_slots_le_handles state cells order shape model
  have alloc := (CertificateFootprint.allocated_perm state.certificate shape model.certificate model.footprint).length_eq
  change ((records.map Prod.fst).filter combined).length ≤ _
  simp only [List.length_append] at count
  change ((records.map Prod.fst).filter core).length ≤ _ at coreCount
  change ((records.map Prod.fst).filter mem).length ≤ _ at memCount
  omega

theorem prefix_inventory {width : Nat} (bits : Nat) (vertices : List Nat) (left right : List (Nat × List Nat))
    (pivot time : Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (matching : CertificateSweep.Matches cells (left++right) A) (unique : ((left++right).map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state) (wf : PaperHashHistory.WellFormed width records)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (size : 7<2^bits)
    (domain : ∀ g ∈ left++right, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hp : pivot<2^bits) (ht : time<2^bits)
    (hn : state.certificate.next+2*(left++right).length+2<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.nextSlot+(left++right).length+1))
    (registered : History.vertices (interpret cells shape) ⊆ vertices)
    (canonical : Canonical bits vertices records) :
    let client := loop width bits left pivot time state.certificate.next state.nextSlot
    let first := meaning client c records
    let resumed := result left pivot time state
    Canonical bits vertices first.records ∧
      ((first.records.map Prod.fst).filter (fun q => @decide
        (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
        (Classical.propDecidable _))).length ≤
        12 * (CertificateFootprint.allocated resumed.certificate).length + 3 * vertices.length + 2 := by
  let client := loop width bits left pivot time state.certificate.next state.nextSlot
  have selected : CertificateSweep.Matches cells left A := fun g h => matching g (List.mem_append_left _ h)
  rw [List.map_append] at unique
  have distinct := (List.nodup_append.mp unique).1
  have leftDomain : ∀ g ∈ left, PaperMemberWordModel.Cell bits g.1 ∧
      ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v := fun g h => domain g (List.mem_append_left _ h)
  have leftLen : left.length ≤ (left++right).length := by simp
  have leftSlot := PaperMachineWordLoop.cell_mono bits (state.nextSlot+left.length+1) _
    (by omega) hs
  have canon := loop_canonical bits vertices left pivot time records state c cells order shape A model selected
    distinct hm hc ho hu hw size leftDomain hp ht (by omega) leftSlot registered canonical
  obtain ⟨outOrder,outShape,checked,semantics,owned,legal,history,_,_⟩ :=
    loop_correct (width:=width) bits left pivot time records state c cells order shape A model selected
      distinct hm hc ho hu hw size leftDomain hp ht (by omega) leftSlot
  have oldUniverse := history.vertices.trans (pending_vertices cells (left.map Prod.fst) pivot time A shape)
  exact ⟨canon,union_inventory bits vertices _ _ _ outOrder outShape semantics checked.represented
    (meaning_wellFormed client c records wf) legal owned (fun _ h => registered (oldUniverse.mem_iff.mp h)) canon⟩

end DynamicLexBFS.PaperWholeSpaceSweep
