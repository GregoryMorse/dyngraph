module
public import HistoryLinear

@[expose] public section

/-! Ordered reconstruction, with grouping and certificate-order obligations
derived from the recorded tree rather than supplied as output contracts. -/
namespace DynamicLexBFS.FringeExact
open History Size CertificateIndex Fringe FringeGrouping FringeInput HistoryLinear Completion
variable {α : Type}

def encode (cells : List (Nat × List α)) : List (α × Nat) :=
  cells.flatMap (fun c => c.2.map (fun v => (v,c.1)))

theorem firstKeys_seen_block (seen : Nat → Bool) (k : Nat) (C : List α)
    (xs : List (α × Nat)) (hk : seen k = true) :
    firstKeys seen (C.map (fun v => (v,k)) ++ xs) = firstKeys seen xs := by
  have he : (fun j => if j = k then true else seen j) = seen := by
    funext j; by_cases hj : j = k <;> simp [hj,hk]
  induction C with
  | nil => rfl
  | cons v vs ih => simpa only [List.map_cons,List.cons_append,firstKeys,hk,ite_true,he] using ih

theorem firstKeys_new_block (seen : Nat → Bool) (k : Nat) (C : List α)
    (xs : List (α × Nat)) (hk : seen k = false) (hn : C ≠ []) :
    firstKeys seen (C.map (fun v => (v,k)) ++ xs) =
      k :: firstKeys (fun j => if j = k then true else seen j) xs := by
  cases C with
  | nil => exact (hn rfl).elim
  | cons v vs =>
    simp only [List.map_cons,List.cons_append,firstKeys,hk,Bool.false_eq_true,ite_false]
    rw [firstKeys_seen_block _ k vs xs (by simp)]

theorem firstKeys_encode (cells : List (Nat × List α)) (seen : Nat → Bool)
    (hn : (cells.map Prod.fst).Nodup) (hc : ∀ c ∈ cells, c.2 ≠ [])
    (hs : ∀ k ∈ cells.map Prod.fst, seen k = false) :
    firstKeys seen (encode cells) = cells.map Prod.fst := by
  induction cells generalizing seen with
  | nil => rfl
  | cons c cs ih =>
    have hn' := List.nodup_cons.mp hn
    rw [encode,List.flatMap_cons,firstKeys_new_block seen c.1 c.2 _
      (hs c.1 (by simp)) (hc c (by simp))]
    congr 1
    exact ih _ hn'.2 (fun c h => hc c (by simp [h])) (by
      intro k hk
      have hne : k ≠ c.1 := fun he => hn'.1 (he ▸ hk)
      simp [hne,hs k (by simp [hk])])

theorem members_block (C : List α) (k j : Nat) (xs : List (α × Nat)) :
    members (C.map (fun v => (v,k)) ++ xs) j =
      (if k = j then C else []) ++ members xs j := by
  induction C with
  | nil => by_cases he : k = j <;> simp [members,he]
  | cons v vs ih =>
    by_cases he : k = j
    · simpa [members,he,List.filter_cons] using ih
    · simp [members,he] at ih ⊢

theorem members_encode_absent (cells : List (Nat × List α)) (k : Nat)
    (hk : k ∉ cells.map Prod.fst) : members (encode cells) k = [] := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    have hh : k ≠ c.1 ∧ k ∉ cs.map Prod.fst := by simpa using hk
    change members (c.2.map (fun v => (v,c.1)) ++ encode cs) k = []
    rw [members_block,ite_eq_right (Ne.symm hh.1),List.nil_append,ih hh.2]

theorem members_encode_member (cells : List (Nat × List α)) (c : Nat × List α)
    (hn : (cells.map Prod.fst).Nodup) (hc : c ∈ cells) : members (encode cells) c.1 = c.2 := by
  induction cells with
  | nil => simp at hc
  | cons d ds ih =>
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hc with he | hm
    · subst c
      have hh := members_encode_absent ds d.1 hn'.1
      change members (d.2.map (fun v => (v,d.1)) ++ encode ds) d.1 = d.2
      rw [members_block,ite_eq_left rfl,hh,List.append_nil]
    · have hne : d.1 ≠ c.1 := fun he => hn'.1 (by rw [he]; exact List.mem_map_of_mem hm)
      have hh := ih hn'.2 hm
      change members (d.2.map (fun v => (v,d.1)) ++ encode ds) c.1 = c.2
      rw [members_block,ite_eq_right hne,List.nil_append,hh]

theorem groups_encode (cells : List (Nat × List α)) (hn : (cells.map Prod.fst).Nodup)
    (hc : ∀ c ∈ cells, c.2 ≠ []) : groups (encode cells) = cells := by
  rw [groups_correct,firstKeys_encode cells _ hn hc (by simp)]
  rw [List.map_map]
  calc
    _ = cells.map id := by
      apply List.map_congr_left
      intro c hm
      simp [members_encode_member cells c hn hm]
    _ = cells := List.map_id _

theorem cutCells_range (T : Nat) (h : Tree α) (i : Nat) (c : Nat × List α)
    (hc : c ∈ cutCells T h i) : i ≤ c.1 ∧ c.1 < i + nodes h := by
  induction h generalizing i with
  | cell C => simp only [cutCells] at hc; split at hc <;> simp_all [nodes]
  | done v t => simp only [cutCells] at hc; split at hc <;> simp_all [nodes]
  | branch k t cache l r ihl ihr =>
    simp only [cutCells] at hc
    split at hc
    · split at hc <;> simp_all [nodes]; omega
    · rcases List.mem_append.mp hc with hl | hr
      · have hh := ihl (i+1) hl; simp only [nodes]; omega
      · have hh := ihr (i+1+nodes l) hr; simp only [nodes]; omega

theorem cutCells_unique (T : Nat) (h : Tree α) (i : Nat) :
    ((cutCells T h i).map Prod.fst).Nodup := by
  induction h generalizing i with
  | cell C => simp only [cutCells]; split <;> simp
  | done v t => simp only [cutCells]; split <;> simp
  | branch k t cache l r ihl ihr =>
    simp only [cutCells]; split
    · split <;> simp
    · rw [List.map_append,List.nodup_append]
      refine ⟨ihl _,ihr _,?_⟩
      intro j hj k hk he
      obtain ⟨a,ha,haj⟩ := List.mem_map.mp hj
      obtain ⟨b,hb,hbj⟩ := List.mem_map.mp hk
      have hla := cutCells_range T l (i+1) a ha
      have hrb := cutCells_range T r (i+1+nodes l) b hb
      omega

theorem cutCells_nonempty (T : Nat) (h : Tree α) (i : Nat) :
    ∀ c ∈ cutCells T h i, c.2 ≠ [] := by
  intro c hc
  exact fringe_cells_nonempty (cut T h) c.2 (by
    rw [← cutCells_fringe T h i]; exact List.mem_map_of_mem hc)

theorem groups_cutLabels (T : Nat) (h : Tree α) (i : Nat) :
    groups (cutLabels T h i) = cutCells T h i := by
  rw [← cutCells_labels]
  exact groups_encode _ (cutCells_unique T h i) (cutCells_nonempty T h i)

/-- This computed memo-walk and stable-grouping stage returns the exact
ordered cut fringe. Leaf handles and the dense parent view specify stored
access; scanning to construct them is not part of the stage cost. -/
theorem stored_fringe_exact [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre suffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre++suffix) (initial r V))
    (he : Equiv stored (run E 1 (pre++suffix) (initial r V))) :
    (groups (labels pre.length stored (attach stored (suffix ++ (fringe stored).flatten)))).map Prod.snd =
      fringe (cut pre.length stored) := by
  rw [stored_ordered_targets E r V pre suffix stored hr hn hv he,groups_cutLabels,cutCells_fringe]

end DynamicLexBFS.FringeExact
