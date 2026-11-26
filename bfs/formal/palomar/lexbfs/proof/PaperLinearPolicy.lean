module
public import PaperLinearResize

@[expose] public section

/-! Numeric one-change capacity policy and the actual paid local resizer.
The input table represents the post-request semantic records under the OLD
cursor. Deriving that input from actual get/put/erase is the next composition,
not an assumed conclusion about a complete dictionary update. -/
namespace DynamicLexBFS.PaperLinearPolicy
open PaperAffineHash PaperLinearCursor PaperLinearResize PaperHashBuckets PaperHashChain PaperBucketRows PaperVerifierMeter

def choose (c : Cursor) (count : Nat) : Cursor :=
  if capacity c<count then grow c else if max 1 count<capacity c then shrink c else c

def repair {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (count : Nat) : Result Table :=
  if capacity c<count then
    let out := split c seed table
    ⟨out.value,out.words+128,out.requests⟩
  else if max 1 count<capacity c then
    let out := merge c seed table
    ⟨out.value,out.words+128,out.requests⟩
  else ⟨table,128,0⟩

theorem choose_valid (c : Cursor) (hc : Valid c) (count : Nat) : Valid (choose c count) := by
  unfold choose
  split
  · exact valid_grow c hc
  · split
    · exact valid_shrink c hc
    · exact hc

theorem choose_capacity (c : Cursor) (hc : Valid c) (old count : Nat)
    (hs : capacity c=max 1 old) (hlo : old≤count+1) (hhi : count≤old+1) :
    capacity (choose c count)=max 1 count := by
  have hp := capacity_positive c
  unfold choose
  split
  · rw [capacity_grow];omega
  · split
    · have hh := capacity_shrink c hc (by omega)
      omega
    · omega

theorem post_load (c : Cursor) (hc : Valid c) (old count : Nat)
    (hs : capacity c=max 1 old) (hhi : count≤old+1) : count≤2*2^c.bits := by
  unfold capacity at hs
  unfold Valid at hc
  omega

theorem chosen_load (c : Cursor) (hc : Valid c) (old count : Nat)
    (hs : capacity c=max 1 old) (hlo : old≤count+1) (hhi : count≤old+1) :
    count≤2*2^(choose c count).bits := by
  have he := choose_capacity c hc old count hs hlo hhi
  have hv := choose_valid c hc count
  unfold capacity at he
  unfold Valid at hv
  omega

theorem repair_correct {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (seed : Seed width) (table : Table) (records : List Entry) (count : Nat)
    (hm : Rows (route c seed) table records) :
    Rows (route (choose c count) seed) (repair c seed table count).value records := by
  unfold repair choose
  split
  · exact split_correct c hc hb seed table records hm
  · split
    · exact merge_correct c hc (by omega) hb seed table records hm
    · exact hm

theorem repair_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry) (old count : Nat)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records)
    (hn : count=records.length) (hs : capacity c=max 1 old) (hlo : old≤count+1) (hhi : count≤old+1) :
    mean (fun seed => units (repair c seed (tables seed) count))≤4096*samples width := by
  by_cases hg : capacity c<count
  · have hl := post_load c hc old count hs hhi
    have ht := split_mean (width:=width) c hc hb tables records hm 2 (by omega)
    have he : (fun seed => units (repair c seed (tables seed) count))=
        (fun seed => units (split c seed (tables seed))+128) := by
      funext seed;simp only [repair,ite_eq_left hg,units];omega
    rw [he,mean_add,mean_constant]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at ht
    omega
  · by_cases hh : max 1 count<capacity c
    · have hl := chosen_load c hc old count hs hlo hhi
      have hec : choose c count=shrink c := by simp only [choose,ite_eq_right hg,ite_eq_left hh]
      rw [hec] at hl
      have ht := merge_mean (width:=width) c hc (by omega) hb tables records hm 2 (by omega)
      have he : (fun seed => units (repair c seed (tables seed) count))=
          (fun seed => units (merge c seed (tables seed))+128) := by
        funext seed;simp only [repair,ite_eq_right hg,ite_eq_left hh,units];omega
      rw [he,mean_add,mean_constant]
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at ht
      omega
    · have he : (fun seed => units (repair c seed (tables seed) count))=(fun _ => 128) := by
        funext seed;simp only [repair,ite_eq_right hg,ite_eq_right hh,units,Nat.add_zero]
      rw [he,mean_constant]
      omega

theorem head_slots (c : Cursor) (old count : Nat) (hs : capacity c=max 1 old) (hlo : old≤count+1) :
    capacity c+2≤count+4 := by omega

theorem local_word_ranges (width : Nat) (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (old count : Nat) (hs : capacity c=max 1 old) (hhi : count≤old+1) :
    capacity c<2^width ∧ 2*capacity c+1<2^width ∧ old<2^width ∧ count<2^width := by
  have hp := Nat.two_pow_pos c.bits
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) hb
  simp only [Nat.pow_succ] at hpow
  unfold Valid at hc
  unfold capacity at hs ⊢
  omega

theorem repair_word_domain_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry) (old count : Nat)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (hf : PaperHashHistory.WellFormed width records)
    (hn : count=records.length) (hs : capacity c=max 1 old) (hlo : old≤count+1) (hhi : count≤old+1) :
    (∀ seed b entry,entry∈(repair c seed (tables seed) count).value b → entry.1<2^width ∧ entry.2<2^width) ∧
      mean (fun seed => units (repair c seed (tables seed) count))≤4096*samples width := by
  refine ⟨?_,repair_mean c hc hb tables records old count hm hn hs hlo hhi⟩
  intro seed b entry he
  have hr := repair_correct c hc hb seed (tables seed) records count (hm seed) b
  exact hf.2 entry (List.mem_filter.mp (hr.mem_iff.mp he)).1

theorem split_frame {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (b : Nat)
    (hp : b≠capacity c) (hl : b≠2*capacity c) (hr : b≠2*capacity c+1) :
    (split c seed table).value b=table b := by simp only [split,splitTable,write,ite_eq_right hp,ite_eq_right hl,ite_eq_right hr]

theorem merge_frame {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (b : Nat)
    (hp : b≠capacity (shrink c)) (hl : b≠2*capacity (shrink c)) (hr : b≠2*capacity (shrink c)+1) :
    (merge c seed table).value b=table b := by simp only [merge,mergeTable,write,ite_eq_right hp,ite_eq_right hl,ite_eq_right hr]

theorem split_chain_records {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (records : List Entry)
    (hm : Rows (route c seed) table records) :
    (table (capacity c)).length+(partition c seed (table (capacity c))).value.1.length+
      (partition c seed (table (capacity c))).value.2.length≤2*records.length := by
  have hp := partition_length c seed (table (capacity c))
  have hr := (hm (capacity c)).length_eq
  have hl := List.length_filter_le (fun entry => decide (route c seed entry.1=capacity c)) records
  omega

end DynamicLexBFS.PaperLinearPolicy
