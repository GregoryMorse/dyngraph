module
public import ProjectionCost
public import RootedLabels

@[expose] public section

namespace DynamicLexBFS.StarGraph
open History Completion ClassicalLabels EqualLabels GenericForest ForestFamily

def edge (n u v : Nat) : Bool := decide (u = 0 ∧ 0 < v ∧ v < n)
def order (n : Nat) : List Nat := List.range n
def certificate (n : Nat) : Tree Nat := run (edge n) 1 (order n) (Size.initial 0 (order n))
def projection (n : Nat) : Forest Nat := ProjectionProgram.project 0 (certificate n)

theorem closed (n : Nat) : Closed (edge n) (order n) := by
  intro u _ v he
  simp only [edge, decide_eq_true_eq] at he
  exact List.mem_range.mpr he.2.2

theorem root_member (n : Nat) (hn : 0 < n) : 0 ∈ order n := List.mem_range.mpr hn

theorem reachable (n : Nat) (hn : 0 < n) (v : Nat) : Reachable (edge n) 0 v ↔ v < n := by
  constructor
  · intro hv
    exact List.mem_range.mp (reachable_in (edge n) 0 (order n) (closed n) (root_member n hn) v hv)
  · intro hv
    by_cases hz : v = 0
    · subst v
      exact .root
    · exact .step .root (by simp [edge]; omega)

theorem leaf_edge (n p v : Nat) (hv : 0 < v) (hvn : v < n) :
    edge n p v = decide (p = 0) := by simp [edge, hv, hvn]

theorem same_leaf_label (n : Nat) (seen : List Nat) (u v : Nat)
    (hu : 0 < u) (hun : u < n) (hv : 0 < v) (hvn : v < n) :
    SameLabel (edge n) seen u v := by
  intro p _
  rw [leaf_edge n p u hu hun, leaf_edge n p v hv hvn]

theorem leaf_labels (n : Nat) (seen leaves : List Nat)
    (hl : ∀ v ∈ leaves, 0 < v ∧ v < n) : Labels (edge n) seen leaves := by
  induction leaves generalizing seen with
  | nil => trivial
  | cons v vs ih =>
    have hv := hl v List.mem_cons_self
    refine ⟨?_, ih (seen ++ [v]) (fun w hw => hl w (List.mem_cons_of_mem v hw))⟩
    intro w hw
    have hw := hl w hw
    exact ((same_iff_comparisons (edge n) seen w v).mp
      (same_leaf_label n seen w v hw.1 hw.2 hv.1 hv.2)).1

theorem labels (n : Nat) : Labels (edge n) [] (order n) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [order, List.range_succ_eq_map]
    refine ⟨(fun _ _ => rfl), leaf_labels (n+1) [0] _ ?_⟩
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hw := List.mem_range.mp hw
    omega

theorem rooted (n : Nat) (hn : 0 < n) : RootedOrder (edge n) 0 (order n) (order n) := by
  apply RootedLabels.rooted_of_labels
  · simp [order, List.head?_range, Nat.ne_of_gt hn]
  · exact List.nodup_range
  · intro v
    simpa [order] using reachable n hn v
  · exact labels n

theorem slice (n : Nat) (hn : 0 < n) (v : Nat) (hv : v < n) (w : Nat) :
    SelectionSlices.Slice (edge n) 0 (List.range v) v w ↔ v ≤ w ∧ w < n := by
  by_cases hz : v = 0
  · subst v
    simpa [SelectionSlices.root_slice] using reachable n hn w
  · constructor
    · intro hs
      have hlt := (reachable n hn w).mp hs.1
      have hnot : ¬ w < v := by simpa using hs.2.1
      exact ⟨by omega, hlt⟩
    · rintro ⟨hvw, hw⟩
      refine ⟨(reachable n hn w).mpr hw, ?_, ?_⟩
      · simp only [List.mem_range]
        omega
      · exact same_leaf_label n _ w v (by omega) hw (by omega) hv

theorem drop_members (n v w : Nat) (hv : v ≤ n) :
    w ∈ (order n).drop v ↔ v ≤ w ∧ w < n := by
  simp only [order, List.range_eq_range', List.drop_range', Nat.mul_one, Nat.zero_add,
    List.mem_range'_1]
  have he : v + (n-v) = n := by omega
  rw [he]

theorem range_prefix (n v : Nat) (pre post : List Nat)
    (he : List.range n = pre ++ v :: post) : pre = List.range v ∧ v < n := by
  have hlen := congrArg List.length he
  simp only [List.length_range, List.length_append, List.length_cons] at hlen
  have hp : pre.length < n := by omega
  have hx : (List.range n)[pre.length]? = some v := by rw [he]; simp
  have hi := List.getElem?_range hp
  have hv : pre.length = v := by rw [hi] at hx; exact Option.some.inj hx
  have ht := congrArg (fun xs : List Nat => xs.take pre.length) he
  simp only [List.take_left, List.take_range, Nat.min_eq_left (Nat.le_of_lt hp)] at ht
  exact ⟨by rw [← hv]; exact ht.symm, by omega⟩

theorem actual_projection (n : Nat) (hn : 0 < n) :
    ProjectionCost.Represents (edge n) 0 (order n) (projection n) ∧
      ProjectionProgram.charge (ProjectionProgram.run 0 (certificate n)) ≤
        12 * ((order n).length + Size.arcs (edge n) (order n)) + 20 :=
  ProjectionCost.recorded_projection (edge n) 0 (order n) (order n) (certificate n)
    (root_member n hn) List.nodup_range (closed n) (rooted n hn) (Equiv.refl _)

theorem node_members (n : Nat) (hn : 0 < n) (q : Node Nat)
    (hq : q ∈ family (projection n)) (w : Nat) :
    w ∈ contents id q ↔ w ∈ (order n).drop q.mark := by
  have ho := (actual_projection n hn).1.1
  have hm : q.mark ∈ order n := by rw [← ho]; exact List.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨pre, post, hp⟩ := List.mem_iff_append.mp hm
  have hr := range_prefix n q.mark pre post hp
  have hs := (actual_projection n hn).1.2.2.2.1 q hq pre post hp w
  rw [hr.1, slice n hn q.mark hr.2 w] at hs
  exact hs.trans (drop_members n q.mark w (Nat.le_of_lt hr.2)).symm

theorem node_length (n : Nat) (hn : 0 < n) (q : Node Nat)
    (hq : q ∈ family (projection n)) : (contents id q).length = n - q.mark := by
  have ho : (GenericForest.labels id (projection n)).Nodup := by
    change (GenericForest.labels id (ProjectionProgram.project 0 (certificate n))).Nodup
    rw [ProjectionCorrect.labels_order (edge n) 0 (order n) (order n) (certificate n)
      (root_member n hn) List.nodup_range (rooted n hn) (Equiv.refl _)]
    exact List.nodup_range
  have hc := contents_nodup id (projection n) ho q hq
  have hd : ((order n).drop q.mark).Nodup := List.nodup_range.drop
  have hp := (List.perm_ext_iff_of_nodup hc hd).mpr (node_members n hn q hq)
  simpa [order] using hp.length_eq


theorem node_contents (n : Nat) (hn : 0 < n) (q : Node Nat)
    (hq : q ∈ family (projection n)) : contents id q = (order n).drop q.mark := by
  have hrange := (actual_projection n hn).1.2.1
  obtain ⟨pre, post, he, _, _⟩ :=
    ForestIntervals.located id (projection n) 0 (order n).length hrange q hq
  have hl := ProjectionCorrect.labels_order (edge n) 0 (order n) (order n) (certificate n)
    (root_member n hn) List.nodup_range (rooted n hn) (Equiv.refl _)
  change GenericForest.labels id (projection n) = order n at hl
  rw [hl] at he
  have hp : List.range n = pre ++ q.mark :: (GenericForest.labels id q.children ++ post) := by
    simpa only [order, contents, id_eq, List.cons_append, List.append_assoc] using he
  have hpre := (range_prefix n q.mark pre _ hp).1
  have hlenpre : pre.length = q.mark := by rw [hpre]; simp
  have hlen := congrArg List.length he
  simp only [order, List.length_range, List.length_append] at hlen
  have hc := node_length n hn q hq
  have hz : post = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hz, List.append_nil] at he
  have hd := congrArg (fun xs : List Nat => xs.drop pre.length) he
  rw [List.drop_left] at hd
  rw [hlenpre] at hd
  exact hd.symm

end DynamicLexBFS.StarGraph
