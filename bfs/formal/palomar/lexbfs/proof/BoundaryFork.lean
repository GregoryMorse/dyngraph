module
public import StoredCutReuse

@[expose] public section

/-! Create a boundary hit event in the pending certificate view. This
program edits actual node/index stores; held member lists are supplied to
the view specification and will be inserted by the named seeding program. -/
namespace DynamicLexBFS.BoundaryFork
open History CertificateHeap CertificateContext
variable {α : Type}

def cellsAfter (cells : Nat → List α) (source fresh : Nat) (H M : List α) : Nat → List α :=
  fun c => if c = fresh then H else if c = source then M else cells c

def fork (state : CollapseView.State α) (target source : Nat) (pivot : α) (time : Nat) :
    CollapseView.State α × Nat :=
  let out := CertificateRecord.fork (CollapseView.certificate state) target (.hit pivot) time
    (.cell state.nextSlot) (.cell source)
  (⟨⟨out.1.heap,CertificateCellMap.hitMap state.stores.cell source state.nextSlot state.nextNode,
      state.stores.done⟩,out.1.next,state.nextSlot+1⟩,out.2+5)

theorem cells_frame (cells : Nat → List α) (ctx : Context α) (target source fresh : Nat)
    (H M : List α) (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source))) :
    ∀ c ∈ outsideSlots ctx, cellsAfter cells source fresh H M c = cells c := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  have hfresh : fresh ∉ outsideSlots ctx :=
    fun hm => hf ((mem_slots_plug ctx _ fresh).mpr (Or.inl hm))
  intro c hc
  have hcs : c ≠ source := fun he => hsource (he ▸ hc)
  have hcf : c ≠ fresh := fun he => hfresh (he ▸ hc)
  simp [cellsAfter,hcs,hcf]

theorem local_history (cells : Nat → List α) (target source fresh next : Nat)
    (pivot : α) (time : Nat) (H M : List α) (hf : fresh ≠ source) :
    interpret (cellsAfter cells source fresh H M)
      (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source)) =
      .branch (.hit pivot) time [] (.cell H) (.cell M) := by
  simp [CertificateRecord.forkShape,CertificateRecord.childShape,interpret,cellsAfter,Ne.symm hf]

theorem whole_history (cells : Nat → List α) (ctx : Context α) (target source fresh next : Nat)
    (pivot : α) (time : Nat) (H M : List α)
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source))) :
    interpret (cellsAfter cells source fresh H M)
      (plug ctx (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source))) =
      fill cells ctx (.branch (.hit pivot) time [] (.cell H) (.cell M)) := by
  have hfs : fresh ≠ source := by
    intro he
    exact hf ((mem_slots_plug ctx _ fresh).mpr (Or.inr (by simp [slots,he])))
  rw [interpret_plug,local_history cells target source fresh next pivot time H M hfs,
    fill_frame cells _ ctx _ (cells_frame cells ctx target source fresh H M hs hf)]

theorem fork_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (target source : Nat) (pivot : α) (time : Nat) (H M : List α)
    (hm : CollapseView.Model state cells (plug ctx (.cell target source)))
    (hp : (H ++ M).Perm (cells source)) :
    CollapseView.Model (fork state target source pivot time).1
      (cellsAfter cells source state.nextSlot H M)
      (plug ctx (CertificateRecord.forkShape target state.nextNode (.hit pivot) time
        (.cell state.nextSlot) (.cell source))) ∧
      (fork state target source pivot time).2 = 12 := by
  have hf : state.nextSlot ∉ slots (plug ctx (.cell target source)) := by
    intro hc
    have h := hm.slotBound state.nextSlot hc
    omega
  have hr := CertificateRecord.fork_correct_cost (CollapseView.certificate state) ctx target source
    (.hit pivot) time (.cell state.nextSlot) (.cell source) hm.stored
  have hv : (vertices (interpret (cellsAfter cells source state.nextSlot H M)
      (plug ctx (CertificateRecord.forkShape target state.nextNode (.hit pivot) time
        (.cell state.nextSlot) (.cell source))))).Perm
        (vertices (interpret cells (plug ctx (.cell target source)))) := by
    rw [whole_history cells ctx target source state.nextSlot state.nextNode pivot time H M hm.slotsUnique hf,
      interpret_plug]
    exact CertificateMachine.fill_vertices_perm cells ctx (.cell (cells source))
      (.branch (.hit pivot) time [] (.cell H) (.cell M)) hp
  refine ⟨⟨hr.1,?_,?_,?_,?_,hv.symm.nodup hm.verticesUnique,?_,?_,?_⟩,?_⟩
  · exact CertificateFootprint.fork_exact (CollapseView.certificate state) ctx target source
      (.hit pivot) time (.cell state.nextSlot) (.cell source) hm.stored hm.footprint
  · exact CertificateCellMap.hit_rep state.stores.cell ctx target source state.nextSlot state.nextNode
      pivot time hm.cellMap hm.slotsUnique hf
  · exact CertificateLeafMap.hit_rep state.stores.done ctx target source state.nextSlot state.nextNode
      pivot time hm.doneMap
  · exact CertificateHit.hit_slots ctx target source state.nextSlot state.nextNode pivot time hm.slotsUnique hf
  · change 0 < state.nextSlot+1
    omega
  · exact CertificateCellMap.hit_bound ctx target source state.nextSlot state.nextNode pivot time hm.slotBound
  · intro c hc
    by_cases hcf : c = state.nextSlot
    · apply (mem_slots_plug ctx _ c).mpr
      exact Or.inr (by simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots,hcf])
    · by_cases hcs : c = source
      · apply (mem_slots_plug ctx _ c).mpr
        exact Or.inr (by simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots,hcs])
      · apply CertificateMachine.hit_slots_include ctx target source state.nextSlot state.nextNode pivot time c
        apply hm.active c
        simpa [cellsAfter,hcf,hcs] using hc
  · change (CertificateRecord.fork (CollapseView.certificate state) target (.hit pivot) time
      (.cell state.nextSlot) (.cell source)).2+5 = 12
    rw [hr.2]

end DynamicLexBFS.BoundaryFork
