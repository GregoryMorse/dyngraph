module
public import PaperBucketRows

@[expose] public section

/-! Closed one-bucket split/merge programs. Hash arithmetic, chain visits,
head creation/clearing/retirement and scalar control all carry word charges.
Rows are shared linked chains; the extensional table is direct-address heads,
not a runtime scan or copied function closure. -/
namespace DynamicLexBFS.PaperLinearResize
open PaperAffineHash PaperLinearCursor PaperHashBuckets PaperHashChain PaperBucketRows PaperVerifierMeter

def side {width : Nat} (c : Cursor) (seed : Seed width) (key : Nat) : Bool :=
  decide (hashPrefix (c.bits+1) seed key%2=0)

theorem grow_route_eq {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width) (seed : Seed width) :
    route (grow c) seed=splitRoute (route c seed) (capacity c) (side c seed) := by
  funext key
  rw [grow_route c hc hb seed key]
  simp only [splitRoute,side,decide_eq_true_eq]

def partition {width : Nat} (c : Cursor) (seed : Seed width) : List Entry → Result (List Entry × List Entry)
  | [] => ⟨([],[]),64,0⟩
  | entry::rest =>
    let out := partition c seed rest
    ⟨if side c seed entry.1 then (entry::out.value.1,out.value.2) else (out.value.1,entry::out.value.2),
      out.words+128,out.requests⟩

theorem partition_refines {width : Nat} (c : Cursor) (seed : Seed width) (row : List Entry) :
    (partition c seed row).value=(row.filter (fun entry => side c seed entry.1),
      row.filter (fun entry => !(side c seed entry.1))) := by
  induction row with
  | nil => rfl
  | cons entry rest ih =>
    cases hs : side c seed entry.1 <;> simp [partition,ih,hs]

theorem partition_bound {width : Nat} (c : Cursor) (seed : Seed width) (row : List Entry) :
    units (partition c seed row)≤256*(row.length+1) := by
  induction row with
  | nil => exact (by change 64≤256; decide)
  | cons entry rest ih =>
    simp only [partition,units,List.length_cons];simp only [units] at ih;omega

theorem partition_length {width : Nat} (c : Cursor) (seed : Seed width) (row : List Entry) :
    (partition c seed row).value.1.length+(partition c seed row).value.2.length=row.length := by
  induction row with
  | nil => rfl
  | cons entry rest ih =>
    cases hs : side c seed entry.1 <;> simp only [partition,hs,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

def split {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) : Result Table :=
  let out := partition c seed (table (capacity c))
  ⟨splitTable table (capacity c) out.value.1 out.value.2,out.words+256,out.requests⟩

theorem split_bound {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) :
    units (split c seed table)≤1024*((table (capacity c)).length+1) := by
  have h := partition_bound c seed (table (capacity c))
  simp only [split,units];simp only [units] at h;omega

theorem split_correct {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (seed : Seed width) (table : Table) (records : List Entry) (hm : Rows (route c seed) table records) :
    Rows (route (grow c) seed) (split c seed table).value records := by
  rw [grow_route_eq c hc hb seed]
  simp only [split,partition_refines]
  exact split_rows (route c seed) (capacity c) (side c seed) table records (capacity_positive c)
    (fun key => route_range c hc (by omega) seed key) hm

def append : List Entry → List Entry → Result (List Entry)
  | [],right => ⟨right,64,0⟩
  | entry::rest,right =>
    let out := append rest right
    ⟨entry::out.value,out.words+64,out.requests⟩

theorem append_refines (left right : List Entry) :
    (append left right).value=left++right ∧ units (append left right)≤256*(left.length+right.length+1) := by
  induction left with
  | nil => refine ⟨rfl,?_⟩;simp only [append,units,List.length_nil];omega
  | cons entry rest ih =>
    refine ⟨by simp only [append,ih.1,List.cons_append],?_⟩
    simp only [append,units,List.length_cons];simp only [units] at ih;omega

def merge {width : Nat} (c : Cursor) (_seed : Seed width) (table : Table) : Result Table :=
  let pivot := capacity (shrink c)
  let out := append (table (2*pivot)) (table (2*pivot+1))
  ⟨mergeTable table pivot out.value,out.words+256,out.requests⟩

theorem merge_bound {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) :
    units (merge c seed table)≤1024*((table (2*capacity (shrink c))).length+
      (table (2*capacity (shrink c)+1)).length+1) := by
  have h := (append_refines (table (2*capacity (shrink c))) (table (2*capacity (shrink c)+1))).2
  simp only [merge,units];simp only [units] at h;omega

theorem merge_correct {width : Nat} (c : Cursor) (hc : Valid c) (hn : 1<capacity c) (hb : c.bits+2≤width)
    (seed : Seed width) (table : Table) (records : List Entry) (hm : Rows (route c seed) table records) :
    Rows (route (shrink c) seed) (merge c seed table).value records := by
  have hbits := shrink_bits c
  have hg := grow_route_eq (shrink c) (valid_shrink c hc) (by omega) seed
  rw [grow_shrink c hc hn] at hg
  rw [hg] at hm
  simp only [merge,(append_refines _ _).1]
  exact merge_rows (route (shrink c) seed) (capacity (shrink c)) (side (shrink c) seed) table records
    (capacity_positive _) (fun key => route_range _ (valid_shrink c hc) (by omega) seed key) hm

theorem pivot_length {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+1≤width)
    (seed : Seed width) (table : Table) (records : List Entry) (hm : Rows (route c seed) table records) :
    (table (capacity c)).length=mass c.bits c.split seed records := by
  rw [(hm (capacity c)).length_eq]
  unfold mass
  congr 1
  apply filter_equal
  intro entry _
  simp only [pivot_bucket c hc hb seed entry.1]

theorem split_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (load : Nat) (hl : records.length≤load*2^c.bits) :
    mean (fun seed => units (split c seed (tables seed)))≤1024*(load+1)*samples width := by
  have hv := mass_bounded_mean (width:=width) c.bits c.split (by omega) hc records load hl
  have hm' := mean_mono (fun seed => units (split c seed (tables seed)))
    (fun seed => 1024*(mass c.bits c.split seed records+1)) (by
      intro seed
      have h := split_bound c seed (tables seed)
      rw [pivot_length (width:=width) c hc (by omega) seed (tables seed) records (hm seed)] at h
      exact h)
  rw [mean_scale,mean_add,mean_constant] at hm'
  have hh := Nat.mul_le_mul_left 1024 (Nat.add_le_add_right hv (samples width*1))
  simp only [Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hm' hh ⊢
  omega

theorem merge_length {width : Nat} (c : Cursor) (hc : Valid c) (hn : 1<capacity c) (hb : c.bits+2≤width)
    (seed : Seed width) (table : Table) (records : List Entry) (hm : Rows (route c seed) table records) :
    (table (2*capacity (shrink c))).length+(table (2*capacity (shrink c)+1)).length=
      mass (shrink c).bits (shrink c).split seed records := by
  have hbits := shrink_bits c
  have hg := grow_route_eq (shrink c) (valid_shrink c hc) (by omega) seed
  rw [grow_shrink c hc hn] at hg
  rw [hg] at hm
  have hr := ((hm (2*capacity (shrink c))).append (hm (2*capacity (shrink c)+1))).trans
    (merge_filter (route (shrink c) seed) (capacity (shrink c)) (side (shrink c) seed) records
      (capacity_positive _) (fun key => route_range _ (valid_shrink c hc) (by omega) seed key))
  have he := hr.length_eq
  simp only [List.length_append] at he
  rw [he]
  unfold mass
  congr 1
  apply filter_equal
  intro entry _
  simp only [pivot_bucket (shrink c) (valid_shrink c hc) (by omega) seed entry.1]

theorem merge_mean {width : Nat} (c : Cursor) (hc : Valid c) (hn : 1<capacity c) (hb : c.bits+2≤width)
    (tables : Seed width → Table) (records : List Entry)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (load : Nat)
    (hl : records.length≤load*2^(shrink c).bits) :
    mean (fun seed => units (merge c seed (tables seed)))≤1024*(load+1)*samples width := by
  have hbits := shrink_bits c
  have hv := mass_bounded_mean (width:=width) (shrink c).bits (shrink c).split (by omega) (valid_shrink c hc) records load hl
  have hm' := mean_mono (fun seed => units (merge c seed (tables seed)))
    (fun seed => 1024*(mass (shrink c).bits (shrink c).split seed records+1)) (by
      intro seed
      have h := merge_bound c seed (tables seed)
      rw [merge_length (width:=width) c hc hn hb seed (tables seed) records (hm seed)] at h
      exact h)
  rw [mean_scale,mean_add,mean_constant] at hm'
  have hh := Nat.mul_le_mul_left 1024 (Nat.add_le_add_right hv (samples width*1))
  simp only [Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hm' hh ⊢
  omega

end DynamicLexBFS.PaperLinearResize
