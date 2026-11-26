module
public import Fringe

@[expose] public section


/-! Stable grouping after the certificate-specific memoized walks.
Function stores specify dictionary primitives. Buckets and the key list
use constant-time cons; the final output reverses them once. No unit-cost
claim is made for executing function stores in Lean or Python dictionaries.
-/
namespace DynamicLexBFS.FringeGrouping
open History Size CertificateIndex MemoWalk Fringe
variable {α : Type}

structure State (α : Type) where
  keys : List Nat
  seen : Nat → Bool
  bucket : Nat → List α

def empty : State α := ⟨[],fun _ => false,fun _ => []⟩

def add (s : State α) (z : α × Nat) : State α :=
  ⟨if s.seen z.2 then s.keys else z.2 :: s.keys,
   fun k => if k = z.2 then true else s.seen k,
   fun k => if k = z.2 then z.1 :: s.bucket k else s.bucket k⟩

def accumulate : List (α × Nat) → State α → State α
  | [], s => s
  | z :: zs, s => accumulate zs (add s z)

/-- The order of first appearances among previously unseen keys. -/
def firstKeys : (Nat → Bool) → List (α × Nat) → List Nat
  | _, [] => []
  | seen, z :: zs =>
    let rest := firstKeys (fun k => if k = z.2 then true else seen k) zs
    if seen z.2 then rest else z.2 :: rest

def members (xs : List (α × Nat)) (k : Nat) : List α :=
  (xs.filter (fun z => z.2 == k)).map Prod.fst

def groups (xs : List (α × Nat)) : List (Nat × List α) :=
  let s := accumulate xs empty
  s.keys.reverse.map (fun k => (k,(s.bucket k).reverse))

theorem accumulate_bucket (xs : List (α × Nat)) (s : State α) (k : Nat) :
    (accumulate xs s).bucket k = (members xs k).reverse ++ s.bucket k := by
  induction xs generalizing s with
  | nil => simp [accumulate,members]
  | cons z zs ih =>
    rw [accumulate,ih]
    by_cases he : k = z.2
    · simp [members,add,he,List.reverse_cons,List.append_assoc]
    · have hn : z.2 ≠ k := Ne.symm he
      simp [members,add,he,hn]

theorem accumulate_keys (xs : List (α × Nat)) (s : State α) :
    (accumulate xs s).keys.reverse = s.keys.reverse ++ firstKeys s.seen xs := by
  induction xs generalizing s with
  | nil => simp [accumulate,firstKeys]
  | cons z zs ih =>
    rw [accumulate,ih]
    simp only [add,firstKeys]
    split <;> simp [List.reverse_cons,List.append_assoc]

theorem accumulate_seen (xs : List (α × Nat)) (s : State α) (k : Nat) :
    (accumulate xs s).seen k = true ↔ s.seen k = true ∨ k ∈ xs.map Prod.snd := by
  induction xs generalizing s with
  | nil => simp [accumulate]
  | cons z zs ih =>
    rw [accumulate,ih]
    simp only [add,List.map_cons,List.mem_cons]
    by_cases he : k = z.2 <;> simp [he,or_comm]

theorem firstKeys_mem (seen : Nat → Bool) (xs : List (α × Nat)) (k : Nat) :
    k ∈ firstKeys seen xs ↔ seen k = false ∧ k ∈ xs.map Prod.snd := by
  induction xs generalizing seen with
  | nil => simp [firstKeys]
  | cons z zs ih =>
    simp only [firstKeys]
    cases hs : seen z.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · simp only [List.mem_cons,ih,List.map_cons]
      by_cases he : k = z.2 <;> simp [he,hs]
    · rw [ih]
      by_cases he : k = z.2 <;> simp [he,hs]

theorem firstKeys_unique (seen : Nat → Bool) (xs : List (α × Nat)) :
    (firstKeys seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [firstKeys]
  | cons z zs ih =>
    simp only [firstKeys]; split
    · exact ih _
    · apply List.nodup_cons.mpr
      exact ⟨by simp [firstKeys_mem],ih _⟩

/-- Exact members, input order within each group, and first-appearance
order of groups, all proved for the computed grouping procedure. -/
theorem groups_correct (xs : List (α × Nat)) :
    groups xs = (firstKeys (fun _ => false) xs).map (fun k => (k,members xs k)) := by
  simp only [groups]
  rw [accumulate_keys]
  simp only [empty,List.reverse_nil,List.nil_append]
  congr 1
  funext k
  simp [accumulate_bucket]

theorem groups_keys_unique (xs : List (α × Nat)) :
    ((groups xs).map Prod.fst).Nodup := by
  rw [groups_correct]
  simpa [List.map_map,Function.comp_def] using firstKeys_unique (fun _ => false) xs

theorem groups_key_membership (xs : List (α × Nat)) (k : Nat) :
    k ∈ (groups xs).map Prod.fst ↔ k ∈ xs.map Prod.snd := by
  rw [groups_correct]
  simp [List.map_map,firstKeys_mem]

theorem groups_length_le (xs : List (α × Nat)) : (groups xs).length ≤ xs.length := by
  have h := (groups_keys_unique xs).length_le_of_subset
    (fun k hk => (groups_key_membership xs k).mp hk)
  simpa using h

theorem sum_add (keys : List Nat) (f g : Nat → Nat) :
    (keys.map (fun k => f k + g k)).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_indicator (keys : List Nat) (z : Nat) :
    (keys.map (fun k => if k = z then 1 else 0)).sum = keys.count z := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases he : k = z <;> simp [he,Nat.add_comm]

theorem members_cons_length (z : α × Nat) (zs : List (α × Nat)) (k : Nat) :
    (members (z::zs) k).length = (if k = z.2 then 1 else 0) + (members zs k).length := by
  by_cases he : k = z.2
  · simp [members,he,Nat.add_comm]
  · simp [members,he,Ne.symm he]

theorem member_mass (keys : List Nat) (xs : List (α × Nat)) (hn : keys.Nodup)
    (hc : xs.map Prod.snd ⊆ keys) :
    (keys.map (fun k => (members xs k).length)).sum = xs.length := by
  induction xs with
  | nil =>
    simp only [members,List.filter_nil,List.map_nil,List.length_nil]
    induction keys with
    | nil => rfl
    | cons k ks ih => simpa using ih (List.nodup_cons.mp hn).2 (by simp)
  | cons z zs ih =>
    have hm : z.2 ∈ keys := hc (by simp)
    have hrest : zs.map Prod.snd ⊆ keys := fun k hk => hc (by simp [hk])
    simp only [members_cons_length]
    have hcount : keys.count z.2 = 1 := by rw [hn.count]; simp [hm]
    rw [sum_add,sum_indicator,hcount,ih hrest]
    simp [Nat.add_comm]

/-- Reversing the bucket lists traverses exactly one entry per input. -/
theorem groups_mass (xs : List (α × Nat)) :
    ((groups xs).map (fun g => g.2.length)).sum = xs.length := by
  rw [groups_correct]
  simp only [List.map_map,Function.comp_def]
  exact member_mass _ xs (firstKeys_unique _ xs)
    (fun k hk => (firstKeys_mem (fun _ => false) xs k).mpr ⟨rfl,hk⟩)

def additionCost : List (α × Nat) → State α → Nat
  | [], _ => 0
  | z :: zs, s => (if s.seen z.2 then 5 else 6) + additionCost zs (add s z)

theorem addition_cost_bound (xs : List (α × Nat)) (s : State α) :
    additionCost xs s ≤ 6*xs.length := by
  induction xs generalizing s with
  | nil => simp [additionCost]
  | cons z zs ih =>
    have hi := ih (add s z)
    simp only [additionCost,List.length_cons]
    split <;> omega

def groupingCost (xs : List (α × Nat)) : Nat :=
  additionCost xs empty + 2*(groups xs).length + ((groups xs).map (fun g => g.2.length)).sum

theorem grouping_cost_bound (xs : List (α × Nat)) : groupingCost xs ≤ 9*xs.length := by
  have ha := addition_cost_bound xs empty
  have hk := groups_length_le xs
  simp only [groupingCost,groups_mass]
  omega

/-- Pair the original vertices with the batch's computed handles. -/
def labels (T : Nat) (h : Tree α) (input : List (α × Nat)) : List (α × Nat) :=
  List.zip (input.map Prod.fst)
    (batch (forest h T) (input.map Prod.snd) (fun _ => none)).answers

theorem labels_correct (T : Nat) (h : Tree α) (input : List (α × Nat)) :
    labels T h input = input.map (fun z => (z.1,target (forest h T) z.2)) := by
  unfold labels
  rw [(certificate_walk_bound h T (input.map Prod.snd)).1]
  simp only [List.map_map,Function.comp_def]
  induction input with
  | nil => rfl
  | cons z zs ih => simpa only [List.map_cons,List.zip_cons_cons] using congrArg (List.cons _) ih

theorem labels_cut_permutation (T : Nat) (h : Tree α) (input : List (α × Nat))
    (hc : Chronological 0 h) (hi : input.Perm (liveLeaves T h 1)) :
    (labels T h input).Perm (cutLabels T h 1) := by
  rw [labels_correct,← certificate_cut_targets T h hc]
  exact hi.map _

theorem grouping_cut_members (T : Nat) (h : Tree α) (input : List (α × Nat)) (k : Nat)
    (hc : Chronological 0 h) (hi : input.Perm (liveLeaves T h 1)) :
    (members (labels T h input) k).Perm (members (cutLabels T h 1) k) :=
  ((labels_cut_permutation T h input hc hi).filter _).map _

/-- Six dictionary/list primitives per addition suffice: two reads,
two writes, and at most two conses. Reversing keys and outputting group
headers costs at most two per input; reversing all bucket entries costs
one per input. This counts primitive operations, not machine time. -/
def stageCost (T : Nat) (h : Tree α) (input : List (α × Nat)) : Nat :=
  (batch (forest h T) (input.map Prod.snd) (fun _ => none)).visits + groupingCost (labels T h input)

theorem stage_cost_bound (T : Nat) (h : Tree α) (input : List (α × Nat)) :
    stageCost T h input ≤ 10*input.length + 2*EventCharge.laterEvents T h := by
  have hb := (certificate_walk_bound h T (input.map Prod.snd)).2
  have hg := grouping_cost_bound (labels T h input)
  rw [labels_correct] at hg
  simp only [List.length_map] at hg
  simp only [List.length_map] at hb
  unfold stageCost
  rw [labels_correct]
  omega

theorem recorded_reconstruction [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (T : Nat) (input : List (α × Nat))
    (he : Equiv stored (run E 1 order (initial r V)))
    (hi : input.Perm (liveLeaves T stored 1)) :
    (labels T stored input).Perm (cutLabels T stored 1) ∧
    groups (labels T stored input) =
      (firstKeys (fun _ => false) (labels T stored input)).map
        (fun k => (k,members (labels T stored input) k)) ∧
    stageCost T stored input ≤ 10*input.length + 2*EventCharge.laterEvents T stored := by
  have hc := (chronological_equiv _ _ he 0).mpr (recorded_chronological E r V order)
  exact ⟨labels_cut_permutation T stored input hc hi,groups_correct _,stage_cost_bound T stored input⟩

theorem suffix_stage_cost [DecidableEq α] (T t : Nat) (E : α → α → Bool)
    (vs V U : List α) (h : Tree α) (input : List (α × Nat))
    (hb : Bounded T h) (hn : (vertices h).Nodup) (hp : (vertices h).Perm V)
    (hv : vs.Nodup) (hu : vs ⊆ U) (hs : input.length ≤ U.length) :
    stageCost T (run E t vs h) input ≤ 12*U.length + 2*weight (degree E V) U := by
  have hw := stage_cost_bound T (run E t vs h) input
  have he := EventCharge.suffix_event_charge T t E vs V U h hb hn hp hv hu
  omega

end DynamicLexBFS.FringeGrouping
