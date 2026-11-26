module
public import PaperReplayCharacterization
public import Instability

@[expose] public section

/-! LEX:extra:distance_witnesses. Moving the sink to index 2 or 3
gives the two displayed orders and their exact Hamming distances. -/
namespace DynamicLexBFS.PaperInstabilityWitnesses
open Completion Relabel Instability

def witness (n k : Nat) : List Nat :=
  List.range k ++ (n-1) :: List.range' k (n-1-k)

private theorem witness_perm (n k : Nat) (room : k < n) :
    (witness n k).Perm (List.range n) := by
  have unique : (witness n k).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range, ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_, List.nodup_range' 1⟩
      simp only [Partition.mem_unit_range]
      omega
    · intro v pre w post same
      subst w
      simp only [List.mem_range] at pre
      simp only [List.mem_cons,Partition.mem_unit_range] at post
      omega
  apply (List.perm_ext_iff_of_nodup unique List.nodup_range).mpr
  intro v
  simp only [witness,List.mem_append,List.mem_range,List.mem_cons,Partition.mem_unit_range]
  omega

private theorem witness_length (n k : Nat) (room : k < n) :
    (witness n k).length=n :=
  (witness_perm n k room).length_eq.trans List.length_range

private theorem vertex_at (n k i : Nat) (room : k < n) (hi : i < n) :
    position (witness n k) 0 i = if i < k then i else if i=k then n-1 else i-1 := by
  let tail := (n-1) :: List.range' k (n-1-k)
  have mem : i < (List.range k ++ tail).length := by
    change i < (witness n k).length
    rw [witness_length n k room]
    exact hi
  change position (List.range k ++ tail) 0 i = if i < k then i else if i=k then n-1 else i-1
  rw [position_eq _ _ _ mem]
  by_cases early : i < k
  · have left : i < (List.range k).length := by simpa only [List.length_range] using early
    rw [ite_eq_left early,List.getElem_append_left left,List.getElem_range]
  · have right : (List.range k).length ≤ i := by
      simpa only [List.length_range] using Nat.le_of_not_gt early
    rw [ite_eq_right early,List.getElem_append_right right]
    simp only [List.length_range]
    by_cases sink : i=k
    · subst i
      simp [tail]
    · have shifted : i-k = (i-k-1)+1 := by omega
      rw [ite_eq_right sink]
      calc
        _ = ((n-1) :: List.range' k (n-1-k))[(i-k-1)+1]'(by
          simp only [List.length_cons,List.length_range']; omega) := getElem_congr_idx shifted
        _ = i-1 := by
          simp only [List.getElem_cons_succ,List.getElem_range',Nat.one_mul]
          omega

private theorem four_point (n k : Nat) (hn : 5 ≤ n) (slot : 2 ≤ k ∧ k ≤ 3) :
    Order.FourPoint (graph (shortcut n) 0 (witness n k)) (witness n k).length := by
  have room : k < n := by omega
  rw [witness_length n k room]
  intro a b c hcb hba han reach miss
  let value := position (witness n k) 0
  have edge (u v : Nat) (hu : u<n) (hv : v<n) :
      graph (shortcut n) 0 (witness n k) u v = shortcut n (value u) (value v) :=
    graph_edge _ _ _ _ _ (by rwa [witness_length n k room]) (by rwa [witness_length n k room])
  rw [edge c a (by omega) han,shortcut_edges n hn] at reach
  rw [edge c b (by omega) (by omega)] at miss
  have noEdge : ¬((value c+1=value b ∧ value b<n) ∨ (value c=1 ∧ value b=n-1)) := by
    intro existsEdge
    rw [(shortcut_edges n hn _ _).mpr existsEdge] at miss
    contradiction
  have casesAt (i : Nat) (hi : i<n) :
      (i<k ∧ value i=i) ∨ (i=k ∧ value i=n-1) ∨ (k<i ∧ value i=i-1) := by
    change (i<k ∧ position (witness n k) 0 i=i) ∨ (i=k ∧ position (witness n k) 0 i=n-1) ∨
      (k<i ∧ position (witness n k) 0 i=i-1)
    rw [vertex_at n k i room hi]
    by_cases early : i<k
    · exact Or.inl ⟨early,ite_eq_left early⟩
    by_cases equal : i=k
    · exact Or.inr (Or.inl ⟨equal,by simp [equal]⟩)
    · exact Or.inr (Or.inr ⟨by omega,by simp [early,equal]⟩)
  have exceptional : k=3 ∧ c=2 ∧ b=3 ∧ a=4 := by
    rcases casesAt a han with ⟨ha,va⟩ | ⟨ha,va⟩ | ⟨ha,va⟩ <;>
      rcases casesAt b (by omega) with ⟨hb,vb⟩ | ⟨hb,vb⟩ | ⟨hb,vb⟩ <;>
      rcases casesAt c (by omega) with ⟨hc,vc⟩ | ⟨hc,vc⟩ | ⟨hc,vc⟩ <;>
      rw [va,vc] at reach <;> rw [vb,vc] at noEdge <;> omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := exceptional
  have one : value 1=1 := by simpa using vertex_at n 3 1 room (by omega)
  have three : value 3=n-1 := by simpa using vertex_at n 3 3 room (by omega)
  have four : value 4=3 := by simpa using vertex_at n 3 4 room (by omega)
  refine ⟨1,by decide,?_,?_⟩
  · rw [edge 1 3 (by omega) (by omega),one,three]
    exact (shortcut_edges n hn _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  · rw [edge 1 4 (by omega) (by omega),one,four]
    cases test : shortcut n 1 3
    · rfl
    · have impossible := (shortcut_edges n hn _ _).mp test
      omega

theorem valid_witness (n k : Nat) (hn : 5 ≤ n) (slot : 2 ≤ k ∧ k ≤ 3) :
    RootedOrder (shortcut n) 0 (List.range n) (witness n k) := by
  have perm := witness_perm n k (by omega)
  apply (PaperReplayCharacterization.rooted_replay_iff_four_point _ _ _ _
    (by simp; omega) List.nodup_range (shortcut_closed n hn) ?_ (perm.nodup_iff.mpr List.nodup_range) ?_).mpr
    (four_point n k hn slot)
  · simp [witness,List.head?_range,show k≠0 by omega]
  · intro v
    rw [perm.mem_iff,List.mem_range]
    exact family_reach n hn true v

theorem witness_distance (n k : Nat) (hn : 5 ≤ n) (slot : 2 ≤ k ∧ k ≤ 3) :
    hamming (List.range n) (witness n k) = n-k := by
  let changed := fun i => position (List.range n) 0 i != position (witness n k) 0 i
  have room : k<n := by omega
  have compare (i : Nat) (inside : i<n) : changed i=true ↔ k≤i := by
    dsimp only [changed]
    rw [position_eq _ _ _ (by simpa using inside), List.getElem_range, vertex_at n k i room inside]
    by_cases early : i<k
    · simp [early,Nat.not_le_of_gt early]
    · by_cases sink : i=k <;> simp [early,sink] <;> omega
  have pieces : List.range n=List.range k++List.range' k (n-k) := by
    have add : k+(n-k)=n := by omega
    simpa only [List.range_eq_range',Nat.zero_add,add] using
      (List.range'_append_1 (s:=0) (m:=k) (n:=n-k)).symm
  change (List.range (List.range n).length).countP changed = n-k
  rw [List.length_range,pieces,List.countP_append]
  have before : (List.range k).countP changed=0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    have early := List.mem_range.mp hi
    intro h
    have contradiction := (compare i (by omega)).mp h
    omega
  have after : (List.range' k (n-k)).countP changed=(List.range' k (n-k)).length := by
    apply List.countP_eq_length.mpr
    intro i hi
    rw [Partition.mem_unit_range] at hi
    exact (compare i (by omega)).mpr hi.1
  rw [before,after,List.length_range',Nat.zero_add]

theorem distance_witnesses (n : Nat) (hn : 5≤n) :
    RootedOrder (shortcut n) 0 (List.range n) (witness n 2) ∧
    RootedOrder (shortcut n) 0 (List.range n) (witness n 3) ∧
    hamming (List.range n) (witness n 2)=n-2 ∧ hamming (List.range n) (witness n 3)=n-3 :=
  ⟨valid_witness n 2 hn (by decide), valid_witness n 3 hn (by decide),
    witness_distance n 2 hn (by decide), witness_distance n 3 hn (by decide)⟩

end DynamicLexBFS.PaperInstabilityWitnesses
