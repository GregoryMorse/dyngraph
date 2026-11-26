module
public import IndexedOwners
public import FringeGrouping

@[expose] public section


/-! Compute cell hits by traversing a pivot's adjacency list and looking
up current owners. Selected vertices have no owner and are skipped.
Grouping uses the existing bucket procedure, not a scan of every cell.
The proofs derive the supplied-hit conditions of IndexedSplit. -/
namespace DynamicLexBFS.NeighborGroups
variable {α : Type} [DecidableEq α]

/-- One owner lookup and one loop unit per neighbor; a live entry adds
a pair construction and a cons. This is the declared normalization. -/
def collect (owner : α → Option Nat) : List α → List (α × Nat) × Nat
  | [] => ([], 0)
  | v :: vs =>
    let entry := owner v
    let rest := collect owner vs
    match entry with
    | none => (rest.1, rest.2 + 2)
    | some c => ((v,c) :: rest.1, rest.2 + 4)

def labels (owner : α → Option Nat) (neighbors : List α) := (collect owner neighbors).1

def groups (owner : α → Option Nat) (neighbors : List α) :=
  FringeGrouping.groups (labels owner neighbors)

omit [DecidableEq α] in
theorem labels_cons (owner : α → Option Nat) (v : α) (vs : List α) :
    labels owner (v :: vs) = match owner v with
      | none => labels owner vs
      | some c => (v,c) :: labels owner vs := by
  cases he : owner v <;> simp [labels, collect, he]

omit [DecidableEq α] in
theorem labels_length (owner : α → Option Nat) (neighbors : List α) :
    (labels owner neighbors).length ≤ neighbors.length := by
  induction neighbors with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    rw [labels_cons]
    cases owner v <;> simp only [List.length_cons] <;> omega

omit [DecidableEq α] in
theorem collect_charge (owner : α → Option Nat) (neighbors : List α) :
    (collect owner neighbors).2 = 2 * neighbors.length + 2 * (labels owner neighbors).length := by
  induction neighbors with
  | nil => rfl
  | cons v vs ih =>
    cases he : owner v <;> simp [collect, labels, he] at ih ⊢ <;> omega

omit [DecidableEq α] in
theorem members_filter (owner : α → Option Nat) (neighbors : List α) (c : Nat) :
    FringeGrouping.members (labels owner neighbors) c =
      neighbors.filter (fun v => owner v == some c) := by
  induction neighbors with
  | nil => rfl
  | cons v vs ih =>
    rw [labels_cons]
    cases he : owner v with
    | none => simp [FringeGrouping.members, he, ← ih]
    | some k =>
      by_cases hk : k = c <;> simp [FringeGrouping.members, he, hk] at ih ⊢ <;> exact ih

omit [DecidableEq α] in
theorem members_nodup (owner : α → Option Nat) (neighbors : List α) (c : Nat)
    (hn : neighbors.Nodup) : (FringeGrouping.members (labels owner neighbors) c).Nodup := by
  rw [members_filter]
  exact hn.filter _

omit [DecidableEq α] in
theorem members_exact (owner : α → Option Nat) (cells : Nat → List α)
    (neighbors : List α) (A : α → Bool) (hr : IndexedOwners.Rep owner cells)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (c : Nat) :
    ∀ v, v ∈ FringeGrouping.members (labels owner neighbors) c ↔
      v ∈ cells c ∧ A v = true := by
  intro v
  rw [members_filter]
  simp only [List.mem_filter, beq_iff_eq, ha v, hr v c, and_comm]

omit [DecidableEq α] in
theorem group_members (owner : α → Option Nat) (neighbors : List α)
    (c : Nat) (hits : List α) (hg : (c,hits) ∈ groups owner neighbors) :
    hits = FringeGrouping.members (labels owner neighbors) c := by
  rw [groups, FringeGrouping.groups_correct] at hg
  obtain ⟨k, _, he⟩ := List.mem_map.mp hg
  cases he
  rfl

omit [DecidableEq α] in
theorem group_nonempty (owner : α → Option Nat) (neighbors : List α)
    (c : Nat) (hits : List α) (hg : (c,hits) ∈ groups owner neighbors) : hits ≠ [] := by
  have hk : c ∈ (FringeGrouping.groups (labels owner neighbors)).map Prod.fst :=
    List.mem_map.mpr ⟨(c,hits),hg,rfl⟩
  have hi := (FringeGrouping.groups_key_membership (labels owner neighbors) c).mp hk
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hi
  have hm : z.1 ∈ FringeGrouping.members (labels owner neighbors) c := by
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simp [he]⟩, rfl⟩
  rw [← group_members owner neighbors c hits hg] at hm
  intro hempty
  simp [hempty] at hm

omit [DecidableEq α] in
theorem grouped_hit_contract (owner : α → Option Nat) (cells : Nat → List α)
    (neighbors : List α) (A : α → Bool) (hr : IndexedOwners.Rep owner cells)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup)
    (c : Nat) (hits : List α) (hg : (c,hits) ∈ groups owner neighbors) :
    hits.Nodup ∧ ∀ v, v ∈ hits ↔ v ∈ cells c ∧ A v = true := by
  rw [group_members owner neighbors c hits hg]
  exact ⟨members_nodup owner neighbors c hn, members_exact owner cells neighbors A hr ha c⟩

omit [DecidableEq α] in
theorem touched_keys_unique (owner : α → Option Nat) (neighbors : List α) :
    ((groups owner neighbors).map Prod.fst).Nodup :=
  FringeGrouping.groups_keys_unique _

omit [DecidableEq α] in
theorem grouped_mass (owner : α → Option Nat) (neighbors : List α) :
    ((groups owner neighbors).map (fun g => g.2.length)).sum = (labels owner neighbors).length :=
  FringeGrouping.groups_mass _

def groupingCharge (owner : α → Option Nat) (neighbors : List α) : Nat :=
  (collect owner neighbors).2 + FringeGrouping.groupingCost (labels owner neighbors)

omit [DecidableEq α] in
theorem grouping_charge_bound (owner : α → Option Nat) (neighbors : List α) :
    groupingCharge owner neighbors ≤ 13 * neighbors.length := by
  have hc := collect_charge owner neighbors
  have hl := labels_length owner neighbors
  have hg := FringeGrouping.grouping_cost_bound (labels owner neighbors)
  unfold groupingCharge
  omega

end DynamicLexBFS.NeighborGroups
