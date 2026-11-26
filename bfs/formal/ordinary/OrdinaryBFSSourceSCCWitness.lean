module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:17. A sparse digraph has `n` source vertices feeding one shared
chain of `n+1` vertices. Each SCC is a singleton, and each source tree
stores the chain separately. A virtual root changes the source query. -/
namespace DynamicLexBFS.OrdinaryBFSSourceSCCWitness
open Completion (Reachable Closed search)
open ArxivBFSBridge (BFSOrder)

abbrev Vertex (n : Nat) := Sum (Fin n) (Fin (n+1))

def edge (n : Nat) : Vertex n → Vertex n → Bool
  | .inl _, .inr j => decide (j.val = 0)
  | .inr i, .inr j => decide (j.val = i.val+1)
  | _, _ => false

def rank {n : Nat} : Vertex n → Nat
  | .inl _ => 0
  | .inr j => j.val+1

def arcs (n : Nat) : List (Vertex n × Vertex n) :=
  (List.finRange n).map (fun i => (.inl i,.inr 0)) ++
  (List.finRange n).map (fun i => (.inr i.castSucc,.inr i.succ))

theorem arc_count (n : Nat) : (arcs n).length = 2*n := by
  simp [arcs]
  omega

theorem arcs_exact (n : Nat) (u v : Vertex n) : (u,v) ∈ arcs n ↔ edge n u v = true := by
  cases u with
  | inl src =>
    cases v with
    | inl dst => simp [arcs,edge]
    | inr dst =>
      simp only [edge,decide_eq_true_eq,Fin.val_eq_zero_iff]
      simp [arcs,List.mem_map,eq_comm]
  | inr src =>
    cases v with
    | inl dst => simp [arcs,edge]
    | inr dst =>
      simp [arcs,List.mem_map,edge]
      constructor
      · rintro ⟨i,first,second⟩
        have tailValue := congrArg Fin.val first
        have headValue := congrArg Fin.val second
        change i.val = src.val at tailValue
        change i.val+1 = dst.val at headValue
        omega
      · intro next
        let i : Fin n := ⟨src.val,by omega⟩
        exact ⟨i,Fin.ext rfl,Fin.ext next.symm⟩

theorem edge_increases (n : Nat) (u v : Vertex n) (arc : edge n u v = true) : rank u < rank v := by
  cases u <;> cases v <;> simp [edge,rank] at * <;> omega

theorem reachable_rank (n : Nat) (u v : Vertex n) (path : Reachable (edge n) u v) : u = v ∨ rank u < rank v := by
  induction path with
  | root => exact .inl rfl
  | @step p q _ e ih =>
    have after := edge_increases n p q e
    rcases ih with same | prior
    · exact .inr (same ▸ after)
    · exact .inr (Nat.lt_trans prior after)

theorem singleton_scc (n : Nat) (u v : Vertex n) (forward : Reachable (edge n) u v)
    (back : Reachable (edge n) v u) : u = v := by
  rcases reachable_rank n u v forward with same | prior
  · exact same
  · rcases reachable_rank n v u back with same | later
    · exact same.symm
    · omega

theorem no_edge_into_source (n : Nat) (p : Vertex n) (s : Fin n) : edge n p (.inl s) = false := by
  cases p <;> rfl

theorem source_sccs (n : Nat) (positive : 0 < n) (v : Vertex n) :
    (∀ u, edge n u v = true → Reachable (edge n) v u) ↔ ∃ s : Fin n, v = .inl s := by
  cases v with
  | inl s => simp [no_edge_into_source]
  | inr j =>
    constructor
    · intro incoming
      have hasPred : ∃ u, edge n u (.inr j) = true := by
        by_cases zero : j.val = 0
        · exact ⟨.inl ⟨0,positive⟩,by simp [edge,zero]⟩
        · let i : Fin (n+1) := ⟨j.val-1,by omega⟩
          exact ⟨.inr i,by simp [edge,i]; omega⟩
      obtain ⟨u,e⟩ := hasPred
      have r := edge_increases n u (.inr j) e
      rcases reachable_rank n (.inr j) u (incoming u e) with same | after
      · rw [same] at r
        exact False.elim ((Nat.lt_irrefl _) r)
      · omega
    · rintro ⟨_,contradiction⟩
      cases contradiction

theorem sink_reached (n : Nat) (s : Fin n) (i : Nat) (limit : i < n+1) :
    Reachable (edge n) (.inl s) (.inr ⟨i,limit⟩) := by
  induction i with
  | zero => exact .step .root (by simp [edge])
  | succ i ih => exact .step (ih (by omega)) (by simp [edge])

theorem source_reached_iff (n : Nat) (s q : Fin n) :
    Reachable (edge n) (.inl s) (.inl q) ↔ s = q := by
  constructor
  · intro path
    rcases reachable_rank n (.inl s) (.inl q) path with equal | prior
    · exact Sum.inl.inj equal
    · simp [rank] at prior
  · rintro rfl
    exact .root

def destinations (n : Nat) (s : Fin n) : List (Vertex n) :=
  .inl s :: (List.finRange (n+1)).map Sum.inr

theorem destinations_exact (n : Nat) (s : Fin n) (v : Vertex n) :
    v ∈ destinations n s ↔ Reachable (edge n) (.inl s) v := by
  cases v with
  | inl q => simp [destinations,source_reached_iff,eq_comm]
  | inr j =>
    have reaches := sink_reached n s j.val j.isLt
    simp [destinations,reaches]

theorem nodup_mapped {α β : Type} (items : List α) (distinct : items.Nodup) (f : α → β)
    (keys : ∀ ⦃a b⦄, f a = f b → a = b) : (items.map f).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact distinct.imp (fun away eq => away (keys eq))

theorem arcs_distinct (n : Nat) : (arcs n).Nodup := by
  let entries (i : Fin n) : Vertex n × Vertex n := (.inl i,.inr 0)
  let chain (i : Fin n) : Vertex n × Vertex n := (.inr i.castSucc,.inr i.succ)
  change ((List.finRange n).map entries ++ (List.finRange n).map chain).Nodup
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · apply nodup_mapped _ (List.nodup_finRange n)
    intro _ _ eq
    exact Sum.inl.inj (congrArg Prod.fst eq)
  · apply nodup_mapped _ (List.nodup_finRange n)
    intro a b eq
    have sameTail : (Sum.inr a.castSucc : Vertex n) = Sum.inr b.castSucc := congrArg Prod.fst eq
    have castEqual : a.castSucc = b.castSucc := Sum.inr.inj sameTail
    exact Fin.ext (congrArg (fun i : Fin (n+1) => i.val) castEqual)
  · intro a inEntries b inChain same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inEntries
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inChain
    have impossible : (Sum.inl i : Vertex n) = Sum.inr j.castSucc := congrArg Prod.fst same
    cases impossible

theorem destinations_distinct (n : Nat) (s : Fin n) : (destinations n s).Nodup := by
  have sinks := nodup_mapped (List.finRange (n+1)) (List.nodup_finRange _)
    (Sum.inr : Fin (n+1) → Vertex n) (fun {_a _b} eq => Sum.inr.inj eq)
  simp [destinations,List.nodup_cons,sinks]

theorem source_tree_size (n : Nat) (s : Fin n) (order : List (Vertex n))
    (bfs : BFSOrder (edge n) (.inl s) order) : order.length = n+2 := by
  have longer := bfs.2.1.length_le_of_subset (fun v seen => (destinations_exact n s v).mpr ((bfs.2.2.1 v).mpr seen))
  have shorter := (destinations_distinct n s).length_le_of_subset
    (fun v seen => (bfs.2.2.1 v).mp ((destinations_exact n s v).mp seen))
  have count : (destinations n s).length = n+2 := by simp [destinations,Nat.add_assoc]
  omega

def vertices (n : Nat) : List (Vertex n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange (n+1)).map Sum.inr

theorem every_vertex (n : Nat) (v : Vertex n) : v ∈ vertices n := by
  cases v <;> simp [vertices]

theorem actual_orders (n : Nat) (s : Fin n) : BFSOrder (edge n) (.inl s) (search (edge n) (.inl s) (vertices n)) := by
  have domain : Closed (edge n) (vertices n) := fun _ _ v _ => every_vertex n v
  have distinct : (vertices n).Nodup := by
    have sources := nodup_mapped (List.finRange n) (List.nodup_finRange _)
      (Sum.inl : Fin n → Vertex n) (fun {_a _b} eq => Sum.inl.inj eq)
    have sinks := nodup_mapped (List.finRange (n+1)) (List.nodup_finRange _)
      (Sum.inr : Fin (n+1) → Vertex n) (fun {_a _b} eq => Sum.inr.inj eq)
    simp [vertices,List.nodup_append,sources,sinks]
  obtain ⟨_,valid⟩ := OrdinaryBFSState.initial_view (edge n) (.inl s) (vertices n) domain (every_vertex n _) distinct
  exact valid.view.bfs

theorem separate_trees_quadratic (n : Nat) (orders : Fin n → List (Vertex n))
    (bfs : ∀ s, BFSOrder (edge n) (.inl s) (orders s)) :
    ((List.finRange n).map (fun s => (orders s).length)).sum = n*(n+2) := by
  have row : (fun s => (orders s).length) = (fun _ => n+2) := funext (fun s => source_tree_size n s (orders s) (bfs s))
  rw [row]
  have sum (items : List (Fin n)) : (items.map (fun _ => n+2)).sum = items.length*(n+2) := by
    induction items with
    | nil => simp
    | cons src rest ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [sum,List.length_finRange]

theorem sparse_quadratic_witness (n : Nat) :
    (vertices n).length = 2*n+1 ∧ (arcs n).length = 2*n ∧ (arcs n).Nodup ∧
      ((List.finRange n).map (fun s => (search (edge n) (.inl s) (vertices n)).length)).sum = n*(n+2) := by
  refine ⟨?_,arc_count n,arcs_distinct n,separate_trees_quadratic n _ (actual_orders n)⟩
  simp [vertices]
  omega

def virtualEdge (n : Nat) : Option (Vertex n) → Option (Vertex n) → Bool
  | none, some (.inl _) => true
  | some u, some v => edge n u v
  | _, _ => false

theorem virtual_reaches_source (n : Nat) (q : Fin n) : Reachable (virtualEdge n) none (some (.inl q)) :=
  .step .root rfl

theorem virtual_root_has_different_domain (n : Nat) (s q : Fin n) (other : s ≠ q)
    (old : List (Vertex n)) (augmented : List (Option (Vertex n)))
    (oldBFS : BFSOrder (edge n) (.inl s) old) (virtualBFS : BFSOrder (virtualEdge n) none augmented) :
    .inl q ∉ old ∧ some (.inl q) ∈ augmented ∧ augmented.head? = some none := by
  refine ⟨?_,(virtualBFS.2.2.1 _).mp (virtual_reaches_source n q),virtualBFS.1⟩
  intro here
  exact other ((source_reached_iff n s q).mp ((oldBFS.2.2.1 _).mpr here))

end DynamicLexBFS.OrdinaryBFSSourceSCCWitness
