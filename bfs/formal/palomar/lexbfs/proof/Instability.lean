module
public import Metric

@[expose] public section

/-! The manuscript's directed path/shortcut instability family for EVERY
n >= 5. The bound is uniform over all valid rooted replay orders. It is
an output-distance theorem, not a representation-independent time bound. -/
namespace DynamicLexBFS.Instability
open Completion Relabel Metric

def path (n u v : Nat) : Bool := decide (u+1 = v ∧ v < n)
def shortcut (n : Nat) := Dynamic.update true (path n) 1 (n-1)
def distance (n v : Nat) := if v = n-1 then 2 else v

theorem path_closed (n : Nat) : Closed (path n) (List.range n) := by
  intro u _ v he
  simp only [path, decide_eq_true_eq] at he
  exact List.mem_range.mpr he.2

theorem shortcut_edges (n : Nat) (_hn : 5 ≤ n) (u v : Nat) :
    shortcut n u v = true ↔ (u+1 = v ∧ v < n) ∨ (u = 1 ∧ v = n-1) := by
  by_cases hu : u = 1 <;> by_cases hv : v = n-1 <;>
    simp [shortcut, Dynamic.update, Dynamic.changed, path, hu, hv] <;> omega

theorem shortcut_closed (n : Nat) (hn : 5 ≤ n) : Closed (shortcut n) (List.range n) := by
  intro u _ v he
  rw [shortcut_edges n hn] at he
  rcases he with he | ⟨_, he⟩ <;> simp only [List.mem_range] <;> omega

theorem path_walk (n v : Nat) (hv : v < n) : Walk (path n) 0 v v := by
  induction v with
  | zero => exact .root
  | succ v ih => exact .step (ih (by omega)) (by simp [path, hv])

theorem shortcut_walk (n : Nat) (hn : 5 ≤ n) (v : Nat) (hv : v < n) :
    Walk (shortcut n) 0 v v := by
  induction v with
  | zero => exact .root
  | succ v ih => exact .step (ih (by omega)) ((shortcut_edges n hn v (v+1)).mpr (Or.inl ⟨rfl, hv⟩))

theorem path_distances (n : Nat) : Distances (path n) 0 (List.range n) id := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v hv; exact path_walk n v (List.mem_range.mp hv)
  · intro u _ v _ he; simp only [path, decide_eq_true_eq] at he; simp only [id_eq]; omega

theorem shortcut_distances (n : Nat) (hn : 5 ≤ n) :
    Distances (shortcut n) 0 (List.range n) (distance n) := by
  refine ⟨by simp [distance]; omega, ?_, ?_⟩
  · intro v hv
    have hvn := List.mem_range.mp hv
    by_cases he : v = n-1
    · subst v
      rw [distance, ite_eq_left rfl]
      exact .step (.step Walk.root ((shortcut_edges n hn 0 1).mpr (Or.inl ⟨rfl, by omega⟩)))
        ((shortcut_edges n hn 1 (n-1)).mpr (Or.inr ⟨rfl, rfl⟩))
    · rw [distance, ite_eq_right he]
      exact shortcut_walk n hn v hvn
  · intro u hu v hv he
    have hun := List.mem_range.mp hu
    have hvn := List.mem_range.mp hv
    rw [shortcut_edges n hn] at he
    unfold distance
    split <;> split <;> omega

theorem family_reach (n : Nat) (hn : 5 ≤ n) (added : Bool) (v : Nat) :
    Completion.Reachable (if added then shortcut n else path n) 0 v ↔ v < n := by
  cases added <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · intro hv; exact List.mem_range.mp (reachable_in _ 0 _ (path_closed n) (by simp; omega) v hv)
    · intro hv; exact walk_reachable _ 0 (path_walk n v hv)
  · constructor
    · intro hv; exact List.mem_range.mp (reachable_in _ 0 _ (shortcut_closed n hn) (by simp; omega) v hv)
    · intro hv; exact walk_reachable _ 0 (shortcut_walk n hn v hv)

theorem family_order_perm (n : Nat) (hn : 5 ≤ n) (added : Bool) (order : List Nat)
    (ho : RootedOrder (if added then shortcut n else path n) 0 (List.range n) order) :
    order.Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup ho.2.1 List.nodup_range).mpr
  intro v
  rw [← ho.2.2.1 v, family_reach n hn added v, List.mem_range]

theorem path_unique_order (n : Nat) (hn : 5 ≤ n) (order : List Nat)
    (ho : RootedOrder (path n) 0 (List.range n) order) : order = List.range n := by
  have hp := family_order_perm n hn false order ho
  have hm := order_distance_monotone (path n) 0 (List.range n) order id
    (path_closed n) (by simp; omega) List.nodup_range ho (path_distances n)
  have hs : order.Pairwise (· ≤ ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [id_eq, position_eq order 0 i hi, position_eq order 0 j hj] using hm i j (by omega) hj
  have hr : (List.range n).Pairwise (· ≤ ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ hij
    simp only [List.getElem_range]; omega
  exact hp.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba) hs hr

theorem smaller_distance_before (n : Nat) (hn : 5 ≤ n) (order : List Nat)
    (ho : RootedOrder (shortcut n) 0 (List.range n) order) (i v : Nat)
    (hi : i < order.length) (hv : v ∈ order)
    (hd : distance n v < distance n (position order 0 i)) : v ∈ order.take i := by
  obtain ⟨j, hj, hjp⟩ := position_exists order 0 v hv
  have hm := order_distance_monotone (shortcut n) 0 (List.range n) order (distance n)
    (shortcut_closed n hn) (by simp; omega) List.nodup_range ho (shortcut_distances n hn)
  have hji : j < i := by
    by_cases hh : i ≤ j
    · have hmono := hm i j hh hj; rw [hjp] at hmono; omega
    · omega
  apply List.mem_take_iff_getElem.mpr
  exact ⟨j, by omega, (position_eq order 0 j hj).symm.trans hjp⟩

/-- Every index from 3 through n-1 changes, whatever the tie at distance 2. -/
theorem shortcut_no_late_fixed_point (n : Nat) (hn : 5 ≤ n) (order : List Nat)
    (ho : RootedOrder (shortcut n) 0 (List.range n) order)
    (j : Nat) (hj : 3 ≤ j) (hjn : j < n) : position order 0 j ≠ j := by
  intro he
  have hp := family_order_perm n hn true order ho
  have hlen : order.length = n := by simpa using hp.length_eq
  have hmem : ∀ v, v < n → v ∈ order := fun v hv => hp.mem_iff.mpr (List.mem_range.mpr hv)
  by_cases hlast : j = n-1
  · have h3 := hmem 3 (by omega)
    obtain ⟨i, hi, hip⟩ := position_exists order 0 3 h3
    have hm := order_distance_monotone (shortcut n) 0 (List.range n) order (distance n)
      (shortcut_closed n hn) (by simp; omega) List.nodup_range ho (shortcut_distances n hn)
    have hh := hm i j (by omega) (by omega)
    rw [hip, he] at hh
    have h3ne : 3 ≠ n-1 := by omega
    simp [distance, hlast, h3ne] at hh
  · let lower := List.range j ++ [n-1]
    have hlow : lower.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨List.nodup_range, by simp, ?_⟩
      intro a ha b hb
      have hab : b = n-1 := List.mem_singleton.mp hb
      have haj := List.mem_range.mp ha
      omega
    have hs : lower ⊆ order.take j := by
      intro v hv
      have hvn : v < n := by
        rcases List.mem_append.mp hv with hv | hv
        · have := List.mem_range.mp hv; omega
        · have := List.mem_singleton.mp hv; omega
      apply smaller_distance_before n hn order ho j v (by omega) (hmem v hvn)
      rw [he]
      simp only [distance, ite_eq_right hlast]
      rcases List.mem_append.mp hv with hv | hv
      · have hvj := List.mem_range.mp hv
        split <;> omega
      · have hvlast := List.mem_singleton.mp hv
        simp only [hvlast, ite_true]
        omega
    have hh := hlow.length_le_of_subset hs
    simp only [lower, List.length_append, List.length_range, List.length_singleton, List.length_take] at hh
    omega

def hamming (xs ys : List Nat) :=
  (List.range xs.length).countP (fun i => position xs 0 i != position ys 0 i)

theorem instability_distance (n : Nat) (hn : 5 ≤ n) (old new : List Nat)
    (hold : RootedOrder (path n) 0 (List.range n) old)
    (hnew : RootedOrder (shortcut n) 0 (List.range n) new) :
    n-3 ≤ hamming old new := by
  rw [path_unique_order n hn old hold]
  unfold hamming
  rw [List.length_range, List.countP_eq_length_filter]
  have hl : (List.range' 3 (n-3)).Nodup := List.nodup_range' 1
  have hs : List.range' 3 (n-3) ⊆ (List.range n).filter
      (fun i => position (List.range n) 0 i != position new 0 i) := by
    intro i hi
    rw [Partition.mem_unit_range] at hi
    have hin : i < n := by omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hin, ?_⟩
    rw [position_eq (List.range n) 0 i (by simpa), List.getElem_range]
    have hne := shortcut_no_late_fixed_point n hn new hnew i hi.1 hin
    simp [Ne.symm hne]
  simpa only [List.length_range'] using hl.length_le_of_subset hs

def pathEdges (n : Nat) : List (Nat × Nat) := (List.range (n-1)).map (fun u => (u,u+1))
def shortcutEdges (n : Nat) := pathEdges n ++ [(1,n-1)]

theorem path_edges_exact (n u v : Nat) : (u,v) ∈ pathEdges n ↔ path n u v = true := by
  simp only [pathEdges, List.mem_map, List.mem_range, Prod.mk.injEq, path, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hau, hav⟩; omega
  · rintro ⟨huv, hvn⟩; exact ⟨u, by omega, rfl, huv⟩

theorem path_edges_unique (n : Nat) : (pathEdges n).Nodup := by
  rw [pathEdges, List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro a b hab he
  exact hab (congrArg Prod.fst he)

theorem shortcut_edges_exact (n : Nat) (hn : 5 ≤ n) (u v : Nat) :
    (u,v) ∈ shortcutEdges n ↔ shortcut n u v = true := by
  rw [shortcutEdges, List.mem_append, path_edges_exact, shortcut_edges n hn]
  simp [path]

/-- Explicit duplicate-free edge lists certify the two linear edge counts. -/
theorem sparse_family (n : Nat) (hn : 5 ≤ n) :
    (pathEdges n).Nodup ∧ (shortcutEdges n).Nodup ∧
    (pathEdges n).length = n-1 ∧ (shortcutEdges n).length = n := by
  refine ⟨path_edges_unique n, ?_, by simp [pathEdges], by simp [shortcutEdges, pathEdges]; omega⟩
  apply List.nodup_append.mpr
  refine ⟨path_edges_unique n, by simp, ?_⟩
  intro a ha b hb he
  have hb' : b = (1,n-1) := List.mem_singleton.mp hb
  have ha' : (1,n-1) ∈ pathEdges n := by simpa [he, hb'] using ha
  rw [path_edges_exact] at ha'
  simp only [path, decide_eq_true_eq] at ha'
  omega

theorem single_arc (n : Nat) (hn : 5 ≤ n) :
    path n 1 (n-1) = false ∧ shortcut n 1 (n-1) = true ∧
    ∀ u v, (u,v) ≠ (1,n-1) → shortcut n u v = path n u v := by
  refine ⟨by simp [path]; omega, by simp [shortcut, Dynamic.update, Dynamic.changed], ?_⟩
  intro u v hne
  by_cases hu : u = 1
  · have hv : v ≠ n-1 := by intro he; exact hne (by simp [hu, he])
    simp [shortcut, Dynamic.update, Dynamic.changed, hu, hv]
  · simp [shortcut, Dynamic.update, hu]

theorem hamming_symm (xs ys : List Nat) (hlen : xs.length = ys.length) :
    hamming xs ys = hamming ys xs := by
  unfold hamming
  rw [hlen]
  congr 1
  funext i
  exact bne_comm

/-- Nonvacuous general-n theorem: both graphs have complete valid orders;
EVERY pair of such orders satisfies the bound in BOTH update directions. -/
theorem general_instability (n : Nat) (hn : 5 ≤ n) :
    (∃ old, RootedOrder (path n) 0 (List.range n) old) ∧
    (∃ new, RootedOrder (shortcut n) 0 (List.range n) new) ∧
    ∀ old new, RootedOrder (path n) 0 (List.range n) old →
      RootedOrder (shortcut n) 0 (List.range n) new →
      n-3 ≤ hamming old new ∧ n-3 ≤ hamming new old := by
  refine ⟨⟨_, search_correct (path n) 0 (List.range n) (path_closed n) (by simp; omega) List.nodup_range⟩,
    ⟨_, search_correct (shortcut n) 0 (List.range n) (shortcut_closed n hn) (by simp; omega) List.nodup_range⟩, ?_⟩
  intro old new hold hnew
  have hb := instability_distance n hn old new hold hnew
  have hl : old.length = new.length :=
    (family_order_perm n hn false old hold).length_eq.trans (family_order_perm n hn true new hnew).length_eq.symm
  exact ⟨hb, by rw [← hamming_symm old new hl]; exact hb⟩

end DynamicLexBFS.Instability
