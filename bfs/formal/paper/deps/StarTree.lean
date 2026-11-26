module
public import StarGraph
public import CertificateIndex

@[expose] public section

namespace DynamicLexBFS.StarTree
open History RecordedSubtree StarGraph

def chain (t : Nat) : List Nat → Tree Nat
  | [] => .cell []
  | [v] => .done v t
  | v :: w :: ws => .branch (.pop v) t [] (.done v t) (chain (t+1) (w :: ws))

theorem refine_false (p t : Nat) (A : Nat → Bool) (h : Tree Nat)
    (hz : ∀ v, A v = false) : refine p t A h = h := by
  have ha : A = fun _ => false := funext hz
  rw [ha]
  induction h with
  | cell C => simp [refine, MemberLists.record, embed]
  | done _ _ => rfl
  | branch k s cache l r ihl ihr => simp only [refine, ihl, ihr]

theorem step_without_arcs (E : Nat → Nat → Bool) (v t : Nat) (h : Tree Nat)
    (hz : ∀ w, E v w = false) : step E v t h = pop v t h :=
  refine_false v t (E v) (pop v t h) hz

theorem run_empty (E : Nat → Nat → Bool) (t : Nat) (todo : List Nat) :
    run E t todo (.cell []) = .cell [] := by
  induction todo generalizing t with
  | nil => rfl
  | cons v vs ih =>
    simpa only [run, step, pop, List.not_mem_nil, ite_false, refine, MemberLists.record,
      List.filter_nil, ite_true, embed] using ih (t+1)

theorem run_no_arcs_cell (E : Nat → Nat → Bool) (t : Nat) (todo : List Nat)
    (hz : ∀ p ∈ todo, ∀ w, E p w = false) :
    run E t todo (.cell todo) = chain t todo := by
  induction todo generalizing t with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => simp [run, step, pop, refine, chain]
    | cons w ws =>
      have hp : pop v t (.cell (v :: w :: ws)) =
          .branch (.pop v) t [] (.done v t) (.cell (w :: ws)) := by simp [pop]
      rw [run, step_without_arcs E v t _ (hz v List.mem_cons_self), hp,
        RecordedSubtree.run_branch, RecordedSubtree.run_done,
        ih (t+1) (fun p hp => hz p (List.mem_cons_of_mem v hp))]
      rfl

theorem leaf_row_false (n v : Nat) (hv : 0 < v) : ∀ w, edge n v w = false := by
  intro w
  simp [edge, Nat.ne_of_gt hv]

theorem actual_leaf_chain (n t : Nat) (leaves : List Nat)
    (hp : ∀ v ∈ leaves, 0 < v) :
    run (edge n) t leaves (.cell leaves) = chain t leaves :=
  run_no_arcs_cell (edge n) t leaves (fun p hm => leaf_row_false n p (hp p hm))


def leaves (m : Nat) : List Nat := List.range' 1 (m+1)

theorem leaves_members (m v : Nat) (hv : v ∈ leaves m) : 0 < v ∧ v < m+2 := by
  have hh : 1 ≤ v ∧ v < 1+(m+1) := List.mem_range'_1.mp hv
  omega

theorem order_split (m : Nat) : order (m+2) = 0 :: leaves m := by
  rw [order, List.range_eq_range']
  rfl

theorem initial_shape (m : Nat) :
    Size.initial 0 (order (m+2)) =
      .branch .root 0 [] (.cell [0]) (.cell (leaves m)) := by
  have hn : leaves m ≠ [] := by simp [leaves]
  rw [order_split]
  simp only [Size.initial, List.erase_cons_head, ite_eq_right hn]

theorem root_step (m : Nat) :
    step (edge (m+2)) 0 1 (Size.initial 0 (order (m+2))) =
      .branch .root 0 [] (.done 0 1)
        (.branch (.hit 0) 1 [] (.cell (leaves m)) (.cell [])) := by
  have hn : leaves m ≠ [] := by simp [leaves]
  have hnot : 0 ∉ leaves m := by
    intro hh
    have hp := leaves_members m 0 hh
    omega
  have hh : ∀ v ∈ leaves m, edge (m+2) 0 v = true := by
    intro v hv
    have hp := leaves_members m v hv
    simp [edge, hp.1, hp.2]
  have hhit : (leaves m).filter (edge (m+2) 0) = leaves m := List.filter_eq_self.mpr hh
  have hmiss : (leaves m).filter (fun v => !edge (m+2) 0 v) = [] :=
    List.filter_eq_nil_iff.mpr (fun v hv => by simp [hh v hv])
  rw [initial_shape]
  simp [step, pop, hnot, refine, MemberLists.record, embed, hhit, hmiss, hn]

theorem certificate_formula (m : Nat) :
    certificate (m+2) =
      .branch .root 0 [] (.done 0 1)
        (.branch (.hit 0) 1 [] (chain 2 (leaves m)) (.cell [])) := by
  have hs := root_step m
  rw [initial_shape] at hs
  unfold certificate
  rw [initial_shape, order_split]
  change run (edge (m+2)) 2 (leaves m)
      (step (edge (m+2)) 0 1 (.branch .root 0 [] (.cell [0]) (.cell (leaves m)))) = _
  rw [hs, RecordedSubtree.run_branch, RecordedSubtree.run_done,
    RecordedSubtree.run_branch,
    actual_leaf_chain (m+2) 2 (leaves m) (fun v hv => (leaves_members m v hv).1),
    run_empty]

theorem chain_nodes (t : Nat) (L : List Nat) (hn : L ≠ []) :
    Size.nodes (chain t L) = 2*L.length-1 := by
  induction L generalizing t with
  | nil => exact False.elim (hn rfl)
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws =>
      have hi := ih (t+1) (by simp)
      change 1 + 1 + Size.nodes (chain (t+1) (w :: ws)) = 2*(v :: w :: ws).length-1
      rw [hi]
      simp only [List.length_cons]
      omega

theorem certificate_nodes (m : Nat) : Size.nodes (certificate (m+2)) = 2*(m+2)+1 := by
  have hc := chain_nodes 2 (leaves m) (by simp [leaves])
  rw [certificate_formula]
  simp only [Size.nodes]
  rw [hc]
  simp only [leaves, List.length_range']
  omega


theorem chain_later_events (t : Nat) (L : List Nat) (ht : 1 < t) :
    EventCharge.laterEvents 1 (chain t L) = L.length-1 := by
  induction L generalizing t with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws =>
      have hi := ih (t+1) (by omega)
      change (if 1 < t then 1 else 0) + 0 +
          EventCharge.laterEvents 1 (chain (t+1) (w :: ws)) =
        (v :: w :: ws).length-1
      rw [ite_eq_left ht, hi]
      simp only [List.length_cons]
      omega

theorem certificate_later_events (m : Nat) :
    EventCharge.laterEvents 1 (StarGraph.certificate (m+2)) = m := by
  rw [certificate_formula]
  simp only [EventCharge.laterEvents, Nat.not_lt_zero, ite_false, Nat.lt_irrefl]
  rw [chain_later_events 2 (leaves m) (by decide)]
  simp [leaves]

end DynamicLexBFS.StarTree
