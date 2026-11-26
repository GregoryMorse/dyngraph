module
public import ArithmeticInventoryBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def ArithmeticPartitionVector : Nat → Type
  | 0 => Unit
  | bound + 1 => ArithmeticPartitionVector bound × Nat

def arithmeticPartitionVectorWeight : (bound : Nat) → ArithmeticPartitionVector bound → Nat
  | 0, _ => 0
  | bound + 1, vector => arithmeticPartitionVectorWeight bound vector.fst + vector.snd * (bound + 1)

def arithmeticPartitionVectors : (bound : Nat) → Nat → List (ArithmeticPartitionVector bound)
  | 0, weight => if weight = 0 then [()] else []
  | bound + 1, weight =>
    (List.range (weight + 1)).flatMap (fun count =>
      if count * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - count * (bound + 1))).map (fun smaller => (smaller, count))
      else [])

theorem arithmetic_partition_vectors_sound (bound weight : Nat) (vector : ArithmeticPartitionVector bound)
    (member : vector ∈ arithmeticPartitionVectors bound weight) :
    arithmeticPartitionVectorWeight bound vector = weight := by
  induction bound generalizing weight with
  | zero =>
    by_cases emptyWeight : weight = 0
    · subst weight
      rfl
    · simp only [arithmeticPartitionVectors, if_neg emptyWeight, List.not_mem_nil] at member
  | succ bound ih =>
    change vector ∈ (List.range (weight + 1)).flatMap (fun count =>
      if count * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - count * (bound + 1))).map (fun smaller => (smaller, count))
      else []) at member
    obtain ⟨count, _, prefixMember⟩ := List.mem_flatMap.mp member
    by_cases allowed : count * (bound + 1) ≤ weight
    · rw [if_pos allowed] at prefixMember
      obtain ⟨smaller, smallerMember, same⟩ := List.mem_map.mp prefixMember
      subst vector
      change arithmeticPartitionVectorWeight bound smaller + count * (bound + 1) = weight
      exact (congrArg (· + count * (bound + 1)) (ih _ smaller smallerMember)).trans (Nat.sub_add_cancel allowed)
    · rw [if_neg allowed] at prefixMember
      exact False.elim (List.not_mem_nil prefixMember)

theorem arithmetic_partition_vectors_complete (bound weight : Nat) (vector : ArithmeticPartitionVector bound)
    (exactWeight : arithmeticPartitionVectorWeight bound vector = weight) :
    vector ∈ arithmeticPartitionVectors bound weight := by
  induction bound generalizing weight with
  | zero =>
    have zero : weight = 0 := exactWeight.symm
    subst weight
    cases vector
    simp only [arithmeticPartitionVectors, arithmeticPartitionVectorWeight]
    exact List.mem_cons_self
  | succ bound ih =>
    rcases vector with ⟨smaller, count⟩
    change arithmeticPartitionVectorWeight bound smaller + count * (bound + 1) = weight at exactWeight
    have allowed : count * (bound + 1) ≤ weight := by omega
    have countBound : count < weight + 1 := by
      have expanded : arithmeticPartitionVectorWeight bound smaller + (count * bound + count) = weight := by
        simpa only [Nat.mul_succ] using exactWeight
      omega
    have remaining : arithmeticPartitionVectorWeight bound smaller = weight - count * (bound + 1) := by omega
    change (smaller, count) ∈ (List.range (weight + 1)).flatMap (fun digit =>
      if digit * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - digit * (bound + 1))).map (fun value => (value, digit))
      else [])
    apply List.mem_flatMap.mpr
    refine ⟨count, List.mem_range.mpr countBound, ?_⟩
    rw [if_pos allowed]
    exact List.mem_map.mpr ⟨smaller, ih _ smaller remaining, rfl⟩

theorem arithmetic_partition_vectors_mem_iff (bound weight : Nat) (vector : ArithmeticPartitionVector bound) :
    vector ∈ arithmeticPartitionVectors bound weight ↔ arithmeticPartitionVectorWeight bound vector = weight :=
  ⟨arithmetic_partition_vectors_sound bound weight vector,
    arithmetic_partition_vectors_complete bound weight vector⟩

end ReducibleFlow.Formal

