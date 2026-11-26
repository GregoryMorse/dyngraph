module
public import PaperWholeSpaceTaggedInventory

@[expose] public section

/-! Only node columns 0–6 and the cell-map column 7 are used in the
certificate's tag-7 region. Retain the absence of the unused columns on
the actual record list, separately from the representation of live rows. -/
namespace DynamicLexBFS.PaperWholeSpaceFieldSupport
open History CertificateHeap PaperHashBuckets PaperHashChain PaperWordKeys
open PaperIndexedWordFrame PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceTaggedInventory

def OffFields (bits q : Nat) : Prop := ¬ CertificateField bits q

def NoUnused (bits : Nat) (records : List Entry) : Prop :=
  ∀ q, PaperMachineFrame.Tagged bits q → OffFields bits q → lookup records q = none

theorem empty (bits : Nat) : NoUnused bits [] :=
  fun _ _ _ => rfl

theorem keep_tagged (bits : Nat) (before after : List Entry)
    (h : NoUnused bits before) (hf : PaperMachineFrame.Frame bits before after) :
    NoUnused bits after := by
  intro q hq ho
  rw [hf q hq]
  exact h q hq ho

theorem keep_off_fields (bits : Nat) (before after : List Entry)
    (h : NoUnused bits before) (hf : Keeps (OffFields bits) before after) :
    NoUnused bits after := by
  intro q hq ho
  rw [hf q ho]
  exact h q hq ho

theorem node_off_fields (bits : Nat) (before after : List Entry)
    (h : PaperCertificateWord.Frame bits before after) : Keeps (OffFields bits) before after := by
  intro q hq
  apply h q
  rintro ⟨node, field, hn, hf, eq⟩
  exact hq ⟨node, field, hn, by omega, eq⟩

theorem outer_off_fields (bits : Nat) (hsize : 7<2^bits) (back : Bool) (slot : Nat) (hs : slot<2^bits) :
    OffFields bits (pack bits (PaperIndexedWordModel.tag back) 0 slot) := by
  rintro ⟨node, field, hnode, hfield, he⟩
  have hf : field<2^bits := by omega
  have htag := (pack_injective bits _ 0 slot 7 node field (Nat.two_pow_pos bits) hs hnode hf he).1
  cases back
  · exact (by decide : PaperIndexedWordModel.tag false ≠ 7) htag
  · exact (by decide : PaperIndexedWordModel.tag true ≠ 7) htag

theorem outer_of_off_fields (bits : Nat) (before after : List Entry) (hsize : 7<2^bits)
    (h : Keeps (OffFields bits) before after) :
    Keeps (PaperMemberWordModel.Outer bits) before after := by
  rintro q (⟨slot, hs, rfl⟩ | ⟨slot, hs, rfl⟩)
  · exact h _ (outer_off_fields bits hsize false slot hs)
  · exact h _ (outer_off_fields bits hsize true slot hs)

theorem write_map_off_fields {width : Nat} (bits cell : Nat) (value : Option Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hc : cell<2^bits) (hv : ∀ n, value = some n → n<2^bits) :
    Keeps (OffFields bits) records (meaning (PaperCellMapWord.write width bits cell value) c records).records := by
  intro q hq
  exact PaperCellMapWord.write_other bits cell value records hw hsize hc hv q
    (fun he => hq ⟨cell, 7, hc, by decide, he⟩)

theorem hit_map_off_fields {width : Nat} (bits source fresh next : Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : source<2^bits) (hf : fresh<2^bits)
    (hn : next+1<2^bits) :
    Keeps (OffFields bits) records (meaning (PaperCellMapWord.hit width bits source fresh next) c records).records := by
  let a := meaning (PaperCellMapWord.write width bits source (some (next+1))) c records
  have left := write_map_off_fields bits source (some (next+1)) records c hw hsize hs
    (by intro n he; cases he; exact hn)
  have right := write_map_off_fields bits fresh (some next) a.records a.cursor hw hsize hf
    (by intro n he; cases he; omega)
  simpa only [PaperCellMapWord.hit, meaning_bind] using keeps_trans _ records a.records _ left right

theorem pop_map_off_fields {width : Nat} (bits source next : Nat) (flag : Bool) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : source<2^bits) (hn : next+1<2^bits) :
    Keeps (OffFields bits) records (meaning (PaperCellMapWord.pop width bits source next flag) c records).records := by
  apply write_map_off_fields bits source _ records c hw hsize hs
  cases flag
  · intro n he
    have eq : next+1 = n := Option.some.inj he
    omega
  · intro _ he
    cases he

theorem occupied_tagged_field (bits : Nat) (records : List Entry) (h : NoUnused bits records)
    (q : Nat) (ht : PaperMachineFrame.Tagged bits q) (hm : q ∈ records.map Prod.fst) :
    CertificateField bits q := by
  exact Classical.byContradiction (fun he => (PaperRowLookup.none_iff records q).mp (h q ht he) hm)

theorem entire_tagged_bound {width : Nat} (bits : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (word : PaperMachineWord.Rep bits records state) (wf : PaperHashHistory.WellFormed width records)
    (hs : NoUnused bits records) :
    let tagged := (records.map Prod.fst).filter
      (fun q => @decide (PaperMachineFrame.Tagged bits q) (Classical.propDecidable _))
    tagged.length ≤ 8 * (handles shape).length := by
  let tagged := fun q => @decide (PaperMachineFrame.Tagged bits q) (Classical.propDecidable _)
  let fields := fun q => @decide (CertificateField bits q) (Classical.propDecidable _)
  have included : (records.map Prod.fst).filter tagged ⊆ (records.map Prod.fst).filter fields := by
    intro q hq
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hq
    have ht' := @of_decide_eq_true (PaperMachineFrame.Tagged bits q) (Classical.propDecidable _) ht
    have hf := occupied_tagged_field bits records hs q ht' hm
    exact List.mem_filter.mpr ⟨hm, @decide_eq_true (CertificateField bits q) (Classical.propDecidable _) hf⟩
  have unique : ((records.map Prod.fst).filter tagged).Nodup := wf.1.filter tagged
  exact Nat.le_trans (List.Nodup.length_le_of_subset unique included)
    (actual_tagged_keys bits records state cells order shape model word wf)

end DynamicLexBFS.PaperWholeSpaceFieldSupport
