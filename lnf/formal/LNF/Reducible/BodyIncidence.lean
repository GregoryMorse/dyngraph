module

public import LNF.CostSums
public import LNF.Reducible.DepthCosts

public section

/-!
Body incidence and weighted closure-record bounds with chronological
multiplicity. Actual execution/provenance supplies body safety and the
candidate schedule in RepairBodyWork; those facts are not assumed as
a desired cost bound. Pointer-only clearing records contribute zero here.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def realRecordHeads (records : List (Option V × List V)) : List V :=
  records.filterMap Prod.fst

@[expose] def closureRecordWork (weight : V → Nat) (records : List (Option V × List V)) : Nat :=
  vertexWeightSum (fun record => match record.1 with
    | none => 0
    | some _ => vertexWeightSum weight record.2) records

theorem realRecordHeads_append (first second : List (Option V × List V)) :
    realRecordHeads (first ++ second) = realRecordHeads first ++ realRecordHeads second := by
  exact List.filterMap_append

theorem realRecordHeads_writeBody [DecidableEq V] (overlay : Overlay V) (head : V) (body : List V) :
    realRecordHeads (writeBody overlay head body).records = realRecordHeads overlay.records ++ [head] := by
  simp only [writeBody, realRecordHeads, List.filterMap_append]
  rfl

theorem realRecordHeads_lift_only (records : List (Option V × List V))
    (liftOnly : ∀ record, record ∈ records → record.1 = none) : realRecordHeads records = [] := by
  induction records with
  | nil => rfl
  | cons record rest ih =>
    have first := liftOnly record List.mem_cons_self
    have tail := ih (fun item member => liftOnly item (List.mem_cons_of_mem record member))
    simpa only [realRecordHeads, List.filterMap_cons, first] using tail

variable [DecidableEq V]

@[expose] def memberRecordHeads (records : List (Option V × List V)) (node : V) : List V :=
  records.filterMap (fun record => if node ∈ record.2 then record.1 else none)

@[expose] def bodyIncidence (records : List (Option V × List V)) (node : V) : Nat :=
  (memberRecordHeads records node).length

def recordMemberCharge (weight : V → Nat) (record : Option V × List V) (node : V) : Nat :=
  match record.1 with
  | none => 0
  | some _ => if node ∈ record.2 then weight node else 0

theorem memberRecordHeads_sublist (records : List (Option V × List V)) (node : V) :
    (memberRecordHeads records node).Sublist (realRecordHeads records) := by
  induction records with
  | nil => exact List.Sublist.refl _
  | cons record rest ih =>
    rcases record with ⟨head, body⟩
    cases head with
    | none =>
      simpa only [memberRecordHeads, realRecordHeads, List.filterMap_cons, Prod.fst, Prod.snd,
        ite_self] using ih
    | some head =>
      by_cases included : node ∈ body
      · simpa only [memberRecordHeads, realRecordHeads, List.filterMap_cons, Prod.fst, Prod.snd,
          if_pos included] using List.Sublist.cons_cons head ih
      · simpa only [memberRecordHeads, realRecordHeads, List.filterMap_cons, Prod.fst, Prod.snd,
          if_neg included] using List.Sublist.cons head ih

theorem memberRecordHeads_sound (records : List (Option V × List V)) (node head : V)
    (included : head ∈ memberRecordHeads records node) :
    ∃ body, (some head, body) ∈ records ∧ node ∈ body := by
  obtain ⟨record, recorded, selected⟩ := List.mem_filterMap.mp included
  rcases record with ⟨parent, body⟩
  dsimp only at selected
  by_cases member : node ∈ body
  · rw [if_pos member] at selected
    exact ⟨body, by simpa only [selected] using recorded, member⟩
  · rw [if_neg member] at selected
    contradiction

omit [DecidableEq V] in
/-- One truly duplicate-free phase contains at most d ancestral headers. -/
theorem ancestorFilter_length_le_depth (J : Jungle V) (heads : List V) (unique : heads.Nodup) (node : V) :
    (heads.filter (fun head => decide (intervalAncestor J head node))).length ≤ parentDepth J (some node) := by
  change (heads.filter (fun head => decide (intervalAncestor J head node))).length ≤
    (parentChain J (some node)).length
  apply List.Nodup.length_le_of_subset (unique.filter _)
  intro head included
  have interval := of_decide_eq_true (List.mem_filter.mp included).2
  exact parentChain_complete J head node ((ancestor_iff_interval J head node).mpr interval)

/-- Records inherit the actual schedule; repetitions between phases are counted. -/
theorem bodyIncidence_le_twice_depth (J : Jungle V) (records : List (Option V × List V))
    (first second : List V) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (schedule : (realRecordHeads records).Sublist (first ++ second))
    (subtrees : ∀ head body, (some head, body) ∈ records → ∀ node, node ∈ body → J.Anc head node)
    (node : V) : bodyIncidence records node ≤ 2 * parentDepth J (some node) := by
  let test := fun head => decide (intervalAncestor J head node)
  have members : (memberRecordHeads records node).filter test = memberRecordHeads records node := by
    apply List.filter_eq_self.mpr
    intro head included
    obtain ⟨body, recorded, member⟩ := memberRecordHeads_sound records node head included
    exact decide_eq_true ((ancestor_iff_interval J head node).mp (subtrees head body recorded node member))
  have ordered := (memberRecordHeads_sublist records node).trans schedule
  have filtered := ordered.filter test
  rw [members] at filtered
  have lengthBound := filtered.length_le
  rw [List.filter_append, List.length_append] at lengthBound
  change (memberRecordHeads records node).length ≤
    (first.filter (fun head => decide (intervalAncestor J head node))).length +
      (second.filter (fun head => decide (intervalAncestor J head node))).length at lengthBound
  have left := ancestorFilter_length_le_depth J first uniqueFirst node
  have right := ancestorFilter_length_le_depth J second uniqueSecond node
  change (memberRecordHeads records node).length ≤ 2 * parentDepth J (some node)
  omega

/-- A successful body's concrete Nodup list is bounded by the registry mask. -/
theorem bodyWeight_le_registry_members (weight : V → Nat) (body vertices : List V)
    (unique : body.Nodup) (registered : ∀ node, node ∈ vertices) :
    vertexWeightSum weight body ≤ vertexWeightSum (fun node => if node ∈ body then weight node else 0) vertices := by
  have contained : body ⊆ vertices.filter (fun node => decide (node ∈ body)) := by
    intro node member
    exact List.mem_filter.mpr ⟨registered node, decide_eq_true member⟩
  have bound := vertexWeightSum_le_of_nodup_subset weight unique contained
  rw [vertexWeightSum_filter] at bound
  simpa only [decide_eq_true_eq] using bound

theorem recordMemberCharge_sum (weight : V → Nat) (records : List (Option V × List V)) (node : V) :
    vertexWeightSum (fun record => recordMemberCharge weight record node) records =
      weight node * bodyIncidence records node := by
  induction records with
  | nil => simp [vertexWeightSum, bodyIncidence, memberRecordHeads]
  | cons record rest ih =>
    rw [vertexWeightSum_cons, ih]
    rcases record with ⟨head, body⟩
    cases head with
    | none => simp [recordMemberCharge, bodyIncidence, memberRecordHeads]
    | some head =>
      by_cases included : node ∈ body <;>
        simp [recordMemberCharge, bodyIncidence, memberRecordHeads, included,
          Nat.mul_add, Nat.add_comm]

/-- Double counting includes every record occurrence, with no header deduplication. -/
theorem closureRecordWork_le_registry_incidence (weight : V → Nat) (records : List (Option V × List V))
    (vertices : List V) (registered : ∀ node, node ∈ vertices)
    (uniqueBodies : ∀ head body, (some head, body) ∈ records → body.Nodup) :
    closureRecordWork weight records ≤
      vertexWeightSum (fun node => weight node * bodyIncidence records node) vertices := by
  have rows : ∀ record, record ∈ records →
      (match record.1 with | none => 0 | some _ => vertexWeightSum weight record.2) ≤
        vertexWeightSum (recordMemberCharge weight record) vertices := by
    rintro ⟨head, body⟩ recorded
    cases head with
    | none => exact Nat.zero_le _
    | some head => exact bodyWeight_le_registry_members weight body vertices (uniqueBodies head body recorded) registered
  calc
    closureRecordWork weight records ≤
        vertexWeightSum (fun record => vertexWeightSum (recordMemberCharge weight record) vertices) records :=
      vertexWeightSum_mono _ _ records rows
    _ = vertexWeightSum (fun node => vertexWeightSum (fun record => recordMemberCharge weight record node) records) vertices :=
      vertexWeightSum_swap (recordMemberCharge weight) records vertices
    _ = vertexWeightSum (fun node => weight node * bodyIncidence records node) vertices := by
      congr 1
      funext node
      exact recordMemberCharge_sum weight records node

theorem closureRecordWork_le_twice_depth_weight (J : Jungle V) (weight : V → Nat)
    (records : List (Option V × List V)) (vertices first second : List V)
    (registered : ∀ node, node ∈ vertices) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (schedule : (realRecordHeads records).Sublist (first ++ second))
    (uniqueBodies : ∀ head body, (some head, body) ∈ records → body.Nodup)
    (subtrees : ∀ head body, (some head, body) ∈ records → ∀ node, node ∈ body → J.Anc head node) :
    closureRecordWork weight records ≤ 2 * vertexWeightSum weight vertices * jungleDepth J vertices := by
  calc
    closureRecordWork weight records ≤ vertexWeightSum (fun node => weight node * bodyIncidence records node) vertices :=
      closureRecordWork_le_registry_incidence weight records vertices registered uniqueBodies
    _ ≤ vertexWeightSum (fun node => weight node * (2 * jungleDepth J vertices)) vertices := by
      apply vertexWeightSum_mono
      intro node included
      have structural := bodyIncidence_le_twice_depth J records first second uniqueFirst uniqueSecond schedule subtrees node
      have maximum := parentDepth_le_jungleDepth J vertices included
      apply Nat.mul_le_mul_left
      omega
    _ = vertexWeightSum weight vertices * (2 * jungleDepth J vertices) :=
      vertexWeightSum_mul_right weight _ vertices
    _ = 2 * vertexWeightSum weight vertices * jungleDepth J vertices := by
      rw [← Nat.mul_assoc, Nat.mul_comm (vertexWeightSum weight vertices) 2]

end LNF.Reducible
