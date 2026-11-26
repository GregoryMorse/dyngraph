module
public import PaperWholeSpaceGraphInventory

@[expose] public section

/-! The actual graph-row edit writes only a live-arc index key and the
two fields of the registered row. This proves the entry-support invariant
used by the occupancy count, including erasure and duplicate edits. -/
namespace DynamicLexBFS.PaperWholeSpaceGraphInventory
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind

theorem put_only {width : Nat} (bits : Nat) (V : List Nat) (field p v : Nat) (value : Option Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+2≤width) (hf : field<4)
    (hp : p<2^bits) (hv : v<2^bits) (allowed : RowKey bits V (pack bits field p v))
    (only : OnlyRows bits V records) :
    OnlyRows bits V (meaning (PaperRowWordModel.put width bits field p v value) c records).records := by
  let k := key width bits field p v
  have kVal := key_value width 2 bits field p v hf hp hv hw
  intro q hq
  change q ∈ (after records (edit width k value)).map Prod.fst at hq
  cases value with
  | none =>
    change q ∈ (dropRecords k.val records).map Prod.fst at hq
    obtain ⟨entry,found,rfl⟩ := List.mem_map.mp hq
    exact only _ (List.mem_map.mpr ⟨entry,PaperHashHistory.drop_subset k.val records found,rfl⟩)
  | some n =>
    change q ∈ (putRecords k.val (PaperHashWords.word width n).val records).map Prod.fst at hq
    rw [putRecords,List.map_cons] at hq
    rcases List.mem_cons.mp hq with equal | present
    · exact (equal.trans kVal).symm ▸ allowed
    · obtain ⟨entry,found,rfl⟩ := List.mem_map.mp present
      exact only _ (List.mem_map.mpr ⟨entry,PaperHashHistory.drop_subset k.val records found,rfl⟩)

theorem metadata_only {width : Nat} (bits : Nat) (V : List Nat) (p v : Nat) (index head : Option Nat)
    (size : Nat) (records : List Entry) (c : Cursor) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (registered : p ∈ V) (only : OnlyRows bits V records) :
    OnlyRows bits V (meaning (PaperRowWordModel.metadata width bits p v index head size) c records).records := by
  let a := meaning (PaperRowWordModel.put width bits 0 p v index) c records
  let b := meaning (PaperRowWordModel.put width bits 1 p 0 head) a.cursor a.records
  have aOnly := put_only (width:=width) bits V 0 p v index records c hw (by decide) hp hv
    (Or.inl ⟨p,v,hp,hv,rfl⟩) only
  have bOnly := put_only (width:=width) bits V 1 p 0 head a.records a.cursor hw (by decide) hp (Nat.two_pow_pos bits)
    (Or.inr ⟨p,registered,hp,Or.inl rfl⟩) aOnly
  have result := put_only (width:=width) bits V 2 p 0 (some size) b.records b.cursor hw (by decide) hp (Nat.two_pow_pos bits)
    (Or.inr ⟨p,registered,hp,Or.inr rfl⟩) bOnly
  simpa only [PaperRowWordModel.metadata,meaning_bind] using result

theorem edit_only {width : Nat} (bits : Nat) (V : List Nat) (ins : Bool) (p v : Nat)
    (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (hm : PaperRowWordModel.Rep bits records state) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (registered : p ∈ V) (only : OnlyRows bits V records) :
    OnlyRows bits V (meaning (PaperRowWordProgram.program width bits ins p v (PaperRowWordModel.native state)) c records).records := by
  let c1 := PaperLinearPolicy.choose c records.length
  let c2 := PaperLinearPolicy.choose c1 records.length
  let c3 := PaperLinearPolicy.choose c2 records.length
  have hi := PaperRowWordModel.get_index bits p v records state c hm hw hp hv
  have hh := PaperRowWordModel.get_head (width:=width) bits p records state c1 hm hw hp
  have hn := PaperRowWordModel.get_count (width:=width) bits p records state c2 hm hw hp
  dsimp only [c1] at hh
  dsimp only [c2,c1] at hn
  cases ins with
  | false =>
    cases found : state.index p v with
    | none =>
      simpa only [PaperRowWordProgram.program,meaning_charge,meaning_bind,hi,found,meaning] using only
    | some h =>
      let out := PaperRowWordModel.eraseNative (PaperRowWordModel.native state) (state.nodes.heads p) h
      have changed := metadata_only (width:=width) bits V p v none out.value.2 (state.counts p-1)
        records c3 hw hp hv registered only
      simpa only [PaperRowWordProgram.program,meaning_charge,meaning_bind,hi,found,hh,hn,meaning] using changed
  | true =>
    cases found : state.index p v with
    | none =>
      let out := PaperRowWordModel.appendNative (PaperRowWordModel.native state) (state.nodes.heads p) v
      have changed := metadata_only (width:=width) bits V p v (some (PaperRowWordModel.native state).nextId)
        out.value.2 (state.counts p+1)
        records c3 hw hp hv registered only
      simpa only [PaperRowWordProgram.program,meaning_charge,meaning_bind,hi,found,hh,hn,meaning] using changed
    | some _ =>
      simpa only [PaperRowWordProgram.program,meaning_charge,meaning_bind,hi,found,meaning] using only

end DynamicLexBFS.PaperWholeSpaceGraphInventory
