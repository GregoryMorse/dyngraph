module
public import StarCount

@[expose] public section

namespace DynamicLexBFS.PaperPartitionMass
open History Completion

theorem cell_mass (C : List Nat) : (fringe (.cell C)).flatten=C := by
  exact Partition.nonempty_flatten C

theorem equiv_mass {a b : Tree Nat} (he : Equiv a b) : (fringe a).flatten.length=(fringe b).flatten.length := by
  induction he with
  | cell hp => rw [cell_mass,cell_mass];exact hp.length_eq
  | done v t => rfl
  | branch hl hr ihl ihr => simp only [fringe,List.flatten_append,List.length_append,ihl,ihr]

theorem initial_mass (r : Nat) (V : List Nat) (hr : r∈V) : (fringe (Size.initial r V)).flatten.length=V.length := by
  have hi : (fringe (Size.initial r V)).flatten=vertices (Size.initial r V) := by
    unfold Size.initial
    split
    · exact cell_mass [r]
    · change (fringe (.cell [r])++fringe (.cell (V.erase r))).flatten=[r]++V.erase r
      rw [List.flatten_append,cell_mass,cell_mass]
  rw [hi]
  exact (Size.initial_vertices r V hr).length_eq

theorem range_remaining_length (n t : Nat) (ht : t≤n) :
    (remaining (StarGraph.order n) ((StarGraph.order n).take t)).length=n-t := by
  have htake : (StarGraph.order n).take t=List.range t := by simp only [StarGraph.order,List.take_range,Nat.min_eq_left ht]
  have hl : (remaining (StarGraph.order n) ((StarGraph.order n).take t)).Nodup := by
    unfold remaining
    exact List.nodup_range.filter _
  have hr : ((StarGraph.order n).drop t).Nodup := List.nodup_range.drop
  have hp := (List.perm_ext_iff_of_nodup hl hr).mpr (by
    intro v
    rw [mem_remaining,htake,StarGraph.drop_members n t v ht]
    simp only [StarGraph.order,List.mem_range]
    omega)
  have hlen := hp.length_eq
  simpa only [List.length_drop,StarGraph.order,List.length_range] using hlen

theorem cells_le_members (Q : List (List Nat)) (hn : ∀ C,C∈Q → C≠[]) : Q.length≤Q.flatten.length := by
  induction Q with
  | nil => exact Nat.le_refl 0
  | cons C Q ih =>
    have hc : 0<C.length := by
      cases C with
      | nil => exact False.elim (hn [] List.mem_cons_self rfl)
      | cons v vs => exact Nat.zero_lt_succ _
    have ht := ih (fun D hD => hn D (List.mem_cons_of_mem C hD))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

end DynamicLexBFS.PaperPartitionMass
