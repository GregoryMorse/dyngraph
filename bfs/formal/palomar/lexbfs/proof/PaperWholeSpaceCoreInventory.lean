module
public import PaperWholeSpaceFieldSupport
public import PaperWholeSpaceInstalled
public import PaperWholeSpaceOuterPopValid

@[expose] public section

/-! Count both resident families in the same actual certificate bank.
The order occupies only cell slots already represented by certificate
nodes, so no extra bound on the next-slot register is used. -/
namespace DynamicLexBFS.PaperWholeSpaceCoreInventory
open History CertificateHeap PaperHashBuckets PaperWholeSpaceFieldSupport
open PaperWholeSpaceOuterSplice

def Counted (bits q : Nat) : Prop :=
  PaperMachineFrame.Tagged bits q ∨ OuterKey bits q

theorem released_model (state : CertificateMachine.State Nat) (slot : Option Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (live : IndexedLinks.Rep (PaperWholeSpaceInstalled.released state slot).partition.outer 0 order) :
    CertificateMachine.Model (PaperWholeSpaceInstalled.released state slot) cells order shape := by
  have members : (PaperWholeSpaceInstalled.released state slot).partition.members = state.partition.members :=
    PaperWholeSpaceOuterCallers.released_members state.partition slot
  refine { model with partition := ⟨?_,live,model.partition.live⟩ }
  rw [members]
  exact model.partition.members

theorem live_slots_le_handles (state : CertificateMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (h : CertificateMachine.Model state cells order shape) :
    order.length ≤ (handles shape).length := by
  have unique := (List.nodup_cons.mp h.partition.outer.1).2
  have slots := List.Nodup.length_le_of_subset unique h.active
  exact Nat.le_trans slots (PaperCertificateSpaceCounts.slots_nodes shape)

theorem core_records_bound {width : Nat} (bits : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape) (word : PaperMachineWord.Rep bits records state)
    (wf : PaperHashHistory.WellFormed width records) (hu : NoUnused bits records)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) :
    let chosen := (records.map Prod.fst).filter (fun q => @decide (Counted bits q) (Classical.propDecidable _))
    chosen.length ≤ 10 * (CertificateFootprint.allocated state.certificate).length + 2 := by
  let tagged := (records.map Prod.fst).filter
    (fun q => @decide (PaperMachineFrame.Tagged bits q) (Classical.propDecidable _))
  let select := fun q => @decide (Counted bits q) (Classical.propDecidable _)
  let combined := (records.map Prod.fst).filter select
  have covers : combined ⊆ tagged ++ outerKeys bits records := by
    intro q hq
    obtain ⟨hm, hselect⟩ := List.mem_filter.mp hq
    rcases @of_decide_eq_true (Counted bits q) (Classical.propDecidable _) hselect with ht | ho
    · exact List.mem_append_left _
        (List.mem_filter.mpr ⟨hm, @decide_eq_true (PaperMachineFrame.Tagged bits q) (Classical.propDecidable _) ht⟩)
    · exact List.mem_append_right _
        (List.mem_filter.mpr ⟨hm, @decide_eq_true (OuterKey bits q) (Classical.propDecidable _) ho⟩)
  have unique : combined.Nodup := wf.1.filter select
  have count := List.Nodup.length_le_of_subset unique covers
  rw [List.length_append] at count
  have track : tagged.length ≤ 8 * (handles shape).length :=
    entire_tagged_bound bits records state cells order shape model word wf hu
  have outer : (outerKeys bits records).length ≤ 2 * (0 :: order).length :=
    contains_outer_keys bits (0 :: order) records ho wf.1
  have live := live_slots_le_handles state cells order shape model
  have allocated := (CertificateFootprint.allocated_perm state.certificate shape model.certificate model.footprint).length_eq
  change combined.length ≤ _
  simp only [List.length_cons] at outer
  omega

end DynamicLexBFS.PaperWholeSpaceCoreInventory
