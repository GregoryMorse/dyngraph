module

public import SccReach.Basic.SCC

/-! Executable transitive closure (Warshall) on Boolean matrices, proved equal to `Reaches` (R15).
This is the bridge that lets `decide` establish facts about concrete graphs (Appendix A). -/

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- A Boolean adjacency matrix. -/
@[expose] def Mat (n : Nat) : Type := Fin n → Fin n → Bool

/-- The digraph of an adjacency matrix. -/
@[expose] def ofMat (M : Mat n) : Digraph n := fun x => VSet.ofPred fun y => M x y = true

theorem edge_ofMat (M : Mat n) (x y : Fin n) : (ofMat M).Edge x y ↔ M x y = true := Iff.rfl

/-- One Warshall step through the pivot `k`. -/
@[expose] def wstep (k : Fin n) (M : Mat n) : Mat n := fun i j => M i j || (M i k && M k j)

/-- Warshall's algorithm (pivots in increasing order). -/
@[expose] def warshall (M : Mat n) : Mat n := (List.finRange n).foldl (fun acc k => wstep k acc) M

/-- Paths of length `>= 1` whose intermediate vertices all lie in `S`. -/
inductive PIn (G : Digraph n) (S : VSet n) : Fin n → Fin n → Prop
  | edge {i j : Fin n} : G.Edge i j → PIn G S i j
  | tail {i m j : Fin n} : PIn G S i m → m ∈ S → G.Edge m j → PIn G S i j

theorem PIn.mono {G : Digraph n} {S T : VSet n} (h : S ⊆ T) {i j : Fin n} (p : PIn G S i j) :
    PIn G T i j := by
  induction p with
  | edge e => exact PIn.edge e
  | tail _ hm e ih => exact PIn.tail ih (h _ hm) e

theorem PIn.empty_iff (G : Digraph n) (i j : Fin n) : PIn G ∅ i j ↔ G.Edge i j := by
  constructor
  · intro p
    cases p with
    | edge e => exact e
    | tail _ hm _ => exact absurd hm id
  · exact PIn.edge

theorem PIn.univ_iff (G : Digraph n) (i j : Fin n) : PIn G VSet.univ i j ↔ G.Reaches i j := by
  constructor
  · intro p
    induction p with
    | edge e => exact Reaches.edge e
    | tail _ _ e ih => exact ih.tail e
  · intro p
    induction p with
    | edge e => exact PIn.edge e
    | tail _ e ih => exact PIn.tail ih trivial e

/-- Appending a path with intermediates in `S` after a vertex in `T ⊇ S ∪ {k}`. -/
theorem PIn.append {G : Digraph n} {T : VSet n} {i k j : Fin n} (p : PIn G T i k) (hk : k ∈ T)
    {S : VSet n} (hS : S ⊆ T) (q : PIn G S k j) : PIn G T i j := by
  induction q with
  | edge e => exact PIn.tail p hk e
  | tail _ hm e ih => exact PIn.tail ih (hS _ hm) e

theorem PIn.insert_iff (G : Digraph n) (S : VSet n) (k i j : Fin n) :
    PIn G (S ∪ {k}) i j ↔ PIn G S i j ∨ (PIn G S i k ∧ PIn G S k j) := by
  have sub : S ⊆ S ∪ {k} := fun v hv => Or.inl hv
  have hk : k ∈ S ∪ {k} := Or.inr rfl
  constructor
  · intro p
    induction p with
    | edge e => exact Or.inl (PIn.edge e)
    | @tail m j' _ hm e ih =>
      rcases hm with hm | hm
      · rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (PIn.tail h hm e)
        · exact Or.inr ⟨h1, PIn.tail h2 hm e⟩
      · have hm' : m = k := hm
        subst hm'
        rcases ih with h | ⟨h1, _⟩
        · exact Or.inr ⟨h, PIn.edge e⟩
        · exact Or.inr ⟨h1, PIn.edge e⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact h.mono sub
    · exact (h1.mono sub).append hk sub h2

theorem wstep_spec {G : Digraph n} {S : VSet n} {M : Mat n}
    (hM : ∀ i j, M i j = true ↔ PIn G S i j) (k : Fin n) :
    ∀ i j, wstep k M i j = true ↔ PIn G (S ∪ {k}) i j := by
  intro i j
  rw [PIn.insert_iff]
  simp only [wstep, Bool.or_eq_true, Bool.and_eq_true, hM]

theorem foldl_wstep_spec {G : Digraph n} (l : List (Fin n)) (S : VSet n) (M : Mat n)
    (hM : ∀ i j, M i j = true ↔ PIn G S i j) :
    ∀ i j, (l.foldl (fun acc k => wstep k acc) M) i j = true ↔
      PIn G (S ∪ VSet.ofPred (fun v => v ∈ l)) i j := by
  induction l generalizing S M with
  | nil =>
    intro i j
    have : S ∪ VSet.ofPred (fun v => v ∈ ([] : List (Fin n))) = S :=
      VSet.ext fun v => by simp
    rw [this]; exact hM i j
  | cons a l ih =>
    intro i j
    have h1 := ih (S ∪ {a}) (wstep a M) (wstep_spec hM a)
    have : (S ∪ {a}) ∪ VSet.ofPred (fun v => v ∈ l) = S ∪ VSet.ofPred (fun v => v ∈ a :: l) :=
      VSet.ext fun v => by
        simp only [VSet.mem_union, VSet.mem_singleton, VSet.mem_ofPred, List.mem_cons]
        grind
    rw [← this]
    exact h1 i j

/-- Warshall's closure decides reachability by paths of length `>= 1`. -/
theorem warshall_iff (M : Mat n) (i j : Fin n) :
    warshall M i j = true ↔ (ofMat M).Reaches i j := by
  unfold warshall
  have h := foldl_wstep_spec (G := ofMat M) (List.finRange n) ∅ M
    (fun i j => ((PIn.empty_iff _ i j).trans (edge_ofMat M i j)).symm) i j
  rw [h, ← PIn.univ_iff]
  have : (∅ : VSet n) ∪ VSet.ofPred (fun v => v ∈ List.finRange n) = VSet.univ :=
    VSet.ext fun v => by simp [VSet.univ]
  rw [this]

end Digraph

end

end SccReach
