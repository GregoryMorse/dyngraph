module
public import PaperPartitionMass
public import PaperVerifierRecordedAcceptance

@[expose] public section

/-! The actual star-graph replay partitions, not the slice projection.
Count every member occurrence and all list/partition output headers. -/
namespace DynamicLexBFS.PaperPartitionOutput
open History Completion PaperPartitionMass

def state (n t : Nat) : Tree Nat := run (StarGraph.edge n) 1 ((StarGraph.order n).take t) (Size.initial 0 (StarGraph.order n))

def snapshot (n t : Nat) : List (List Nat) := fringe (state n t)

def allPartitions (n : Nat) : List (List (List Nat)) := (List.range n).map (snapshot n)

def members (n : Nat) : Nat := (allPartitions n).flatten.flatten.length

def outputWords (n : Nat) : Nat := n+(allPartitions n).flatten.length+members n

theorem partition_count (n : Nat) : (allPartitions n).length=n := by
  simp only [allPartitions,List.length_map,List.length_range]

theorem prefix_valid (n : Nat) (hn : 0<n) (t : Nat) :
    Execution.Valid (StarGraph.edge n) 0 [] 1 ((StarGraph.order n).take t) (Size.initial 0 (StarGraph.order n)) := by
  apply ((valid_append (StarGraph.edge n) 0 [] ((StarGraph.order n).take t) ((StarGraph.order n).drop t) 1
    (Size.initial 0 (StarGraph.order n))).mp ?_).1
  rw [List.take_append_drop]
  exact (StarGraph.rooted n hn).2.2.2

theorem prefix_mass (n : Nat) (hn : 0<n) (t : Nat) (ht : t<n) : (snapshot n t).flatten.length=n-t := by
  by_cases hz : t=0
  · subst t
    change (fringe (run (StarGraph.edge n) 1 ((StarGraph.order n).take 0) (Size.initial 0 (StarGraph.order n)))).flatten.length=n-0
    simp only [List.take_zero,run,Nat.sub_zero]
    simpa only [StarGraph.order,List.length_range] using initial_mass 0 (StarGraph.order n) (StarGraph.root_member n hn)
  · have hne : (StarGraph.order n).take t≠[] := by
      intro he
      have hlen := congrArg List.length he
      simp only [StarGraph.order,List.take_range,List.length_range,Nat.min_eq_left (Nat.le_of_lt ht),List.length_nil] at hlen
      exact hz hlen
    have hready := ready_prefix (StarGraph.edge n) 0 (StarGraph.order n) ((StarGraph.order n).take t)
      (StarGraph.root_member n hn) List.nodup_range hne (prefix_valid n hn t)
    obtain ⟨reference,heq,hpart⟩ := hready.partition
    calc
      _=(fringe reference).flatten.length := equiv_mass heq
      _=(remaining (StarGraph.order n) ((StarGraph.order n).take t)).length := by
        rw [hpart]
        exact (Partition.classes_vertices (StarGraph.edge n) ((StarGraph.order n).take t)
          (remaining (StarGraph.order n) ((StarGraph.order n).take t))).length_eq
      _=n-t := range_remaining_length n t (Nat.le_of_lt ht)

theorem sum_mass (n : Nat) (hn : 0<n) (times : List Nat) (ht : ∀ t,t∈times → t<n) :
    (times.map (snapshot n)).flatten.flatten.length=(times.map (fun t => n-t)).sum := by
  induction times with
  | nil => rfl
  | cons t times ih =>
    have hh := prefix_mass n hn t (ht t List.mem_cons_self)
    have hs := ih (fun s h => ht s (List.mem_cons_of_mem t h))
    simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.length_append,List.sum_cons]
    rw [hh,hs]

theorem total_mass (n : Nat) (hn : 0<n) : members n=StarCount.triangular n := by
  exact sum_mass n hn (List.range n) (fun t ht => List.mem_range.mp ht)

theorem words_quadratic (n : Nat) (hn : 0<n) : n*n≤2*outputWords n ∧ outputWords n≤3*(n*n) := by
  have hm := StarCount.triangular_bounds n hn
  rw [←total_mass n hn] at hm
  have hc : (allPartitions n).flatten.length≤members n := cells_le_members _ (by
    intro C hC
    obtain ⟨Q,hQ,hC⟩ := List.mem_flatten.mp hC
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hQ
    subst Q
    exact fringe_cells_nonempty (state n t) C hC)
  have hn' : n≤n*n := by
    have h := Nat.mul_le_mul_left n (show 1≤n by omega)
    simpa only [Nat.mul_one] using h
  unfold outputWords
  omega

theorem actual_witness (n : Nat) (hn : 0<n) :
    RootedOrder (StarGraph.edge n) 0 (StarGraph.order n) (StarGraph.order n) ∧
      members n=n*(n+1)/2 ∧ n*n≤2*outputWords n ∧ outputWords n≤3*(n*n) := by
  exact ⟨StarGraph.rooted n hn,(total_mass n hn).trans (StarCount.triangular_div n),(words_quadratic n hn).1,(words_quadratic n hn).2⟩

end DynamicLexBFS.PaperPartitionOutput
