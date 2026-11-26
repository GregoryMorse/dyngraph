module
public import CleanupBucketOrder

@[expose] public section

/-! Read the actual post-search live partition. Its membership and visit
flags are derived from the completed stored model, including old residue. -/
namespace DynamicLexBFS.CleanupResidue
open History Completion CertificateHeap
variable {α : Type} [DecidableEq α]

def read (state : OrderCore.State α) : List α × Nat :=
  let found := PartitionRead.residue state.machine.base.partition (state.registered+1)
  (found.1,found.2+2)

theorem read_correct_cost (E : α → α → Bool) (r : α) (V selected : List α)
    (state : OrderCore.State α) (hm : OrderCore.Model E r V selected state)
    (hr : r ∈ V) (hn : V.Nodup) :
    (read state).1.Perm (remaining V selected) ∧
      (read state).2 ≤ 9*(remaining V selected).length+7 ∧
      IndexedReach.Seen state.machine.visited selected := by
  obtain ⟨cells,order,shape,hbase,he,_⟩ := hm.machine.2
  have hQ := PartitionIdentity.leaf_fringe state.machine selected
    (run E 1 selected (Size.initial r V)) cells order shape hm.machine hbase he
  have hne : selected ≠ [] := by
    intro h
    have hh := hm.rooted.1
    rw [h] at hh
    cases hh
  have hready := ready_prefix E r V selected hr hn hne hm.rooted.2.2.2
  have hperm := StoredPrefix.ready_fringe E r V selected (interpret cells shape)
    (ready_equiv E r V selected (interpret cells shape) _ hready he)
  have hf := StoredEnumeration.recorded_fuel E r V selected (interpret cells shape) hr he
  have hbound : (order.map cells).flatten.length < state.registered+1 := by
    rw [hQ,hm.registered]
    exact hf
  have hread := PartitionRead.residue_linear state.machine.base.partition cells order
    (state.registered+1) hbase.partition hbound
  have hmass : (order.map cells).flatten.length = (remaining V selected).length := by
    rw [hQ]
    exact hperm.length_eq
  have hcost := hread.2
  rw [hmass] at hcost
  obtain ⟨_,_,_,_,hseen,_,_⟩ := hm.machine.1
  refine ⟨?_,?_,hseen⟩
  · simpa only [read,hread.1,hQ] using hperm
  · change (PartitionRead.residue state.machine.base.partition (state.registered+1)).2+2 ≤ _
    omega

theorem read_members (E : α → α → Bool) (r : α) (V selected : List α)
    (state : OrderCore.State α) (hm : OrderCore.Model E r V selected state)
    (hr : r ∈ V) (hn : V.Nodup) (v : α) :
    v ∈ (read state).1 ↔ v ∈ V ∧ v ∉ selected := by
  rw [(read_correct_cost E r V selected state hm hr hn).1.mem_iff,mem_remaining]

end DynamicLexBFS.CleanupResidue
