module

public import LNF.Irreducible.ChainIdentity

public section

/-! Invariants I2--I4 for the collapse (`irred:inv:subtree`, `irred:inv:entries`,
`irred:inv:types`).  I1 identifies the maintained state with the collapse, so these are
proved for the collapse itself. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- I2: bodies lie in the header's subtree, `H[v]` is a proper DFS ancestor, and intervals nest
strictly along header chains. -/
theorem subtree_nested (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (∀ h u, h ∈ O → u ∈ O → u ≠ h → LNF.LocalBody C.edge (C.jungle.Anc h) h u →
      C.jungle.Anc h u) ∧
    (∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v) ∧
    (∀ u h, u ∈ O → Chain K u h → u ≠ h →
      C.jungle.pre (some h) < C.jungle.pre (some u) ∧
        C.jungle.post (some u) < C.jungle.post (some h)) := by
  intro K
  obtain ⟨lam1, lam2, _, _⟩ := laminarity C verts edgeIn parentIn memO sort
  refine ⟨fun h u hO uO _ lb => lb.1, fun v p e => ?_, fun u h uO ch ne => (lam2 u h uO ch).2 ne⟩
  obtain ⟨a, b, _⟩ := lam1 v p e
  exact ⟨a, b⟩

/-- I3: the records of `h` are exactly the outside in-edges of its non-header members; each
recorded entry vertex is a descendant of `h`, each recorded predecessor is not. -/
theorem records_exact (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g : Nat} (gO : g ∈ O) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (∀ w u, (w, u) ∈ K.ent g ↔
      (u ≠ g ∧ LNF.LocalBody C.edge (C.jungle.Anc g) g u ∧ C.edge w u ∧ ¬ C.jungle.Anc g w)) ∧
    (∀ w u, (w, u) ∈ K.ent g → C.jungle.Anc g u ∧ ¬ C.jungle.Anc g w ∧ C.edge w u) := by
  intro K
  have key : ∀ w u, (w, u) ∈ K.ent g ↔
      (u ≠ g ∧ LNF.LocalBody C.edge (C.jungle.Anc g) g u ∧ C.edge w u ∧ ¬ C.jungle.Anc g w) := by
    intro w u
    have wu : (w, u) ∈ K.ent g → u ∈ O := fun m =>
      (memO u).mpr (edgeIn w u (by
        have := fin_ent_edge (ofConfiguration_good C verts edgeIn parentIn) memO sort m
        exact (ofConfiguration_edge C verts w u).mp this)).2
    constructor
    · intro m
      exact (record_identity_configuration C verts edgeIn parentIn memO sort gO (wu m)).mp m
    · intro h
      have uO : u ∈ O := (memO u).mpr (edgeIn w u h.2.2.1).2
      exact (record_identity_configuration C verts edgeIn parentIn memO sort gO uO).mpr h
  exact ⟨key, fun w u m => by
    obtain ⟨_, lb, e, o⟩ := (key w u).mp m
    exact ⟨lb.1, o, e⟩⟩

/-- I4: the type of `h` is determined by its records and back edges, and the counts agree. -/
theorem types_counts_exact (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {h : Nat} (hO : h ∈ O) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (K.typ h = .irreducible ↔ K.ent h ≠ []) ∧
    ((K.typ h = .reducible ∨ K.typ h = .irreducible) ↔
      ∃ u, u ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h u) ∧
    (K.typ h = .self ↔
      (∀ v, C.edge v h → v ≠ h → ¬ C.jungle.Anc h v) ∧ C.edge h h) ∧
    (O.countP (fun v => decide (K.typ v = .irreducible)) =
      O.countP (fun v => decide (K.ent v ≠ []))) := by
  intro K
  have good := ofConfiguration_good C verts edgeIn parentIn
  have fin : ∀ {g}, g ∈ O → ∀ done R', O = done ++ g :: R' →
      K.typ g = (step (Flow.ofConfiguration C verts)
        (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) g).typ g ∧
      K.ent g = recordsOf (closure (Flow.ofConfiguration C verts)
        (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) g) := by
    intro g gO done R' eq
    have c : Ctx (Flow.ofConfiguration C verts) O done g R' := ⟨good, memO, eq, sort⟩
    have split : K = R'.foldl (step (Flow.ofConfiguration C verts))
        (step (Flow.ofConfiguration C verts)
          (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) g) := by
      show collapse (Flow.ofConfiguration C verts) O = _
      unfold collapse; rw [eq, List.foldl_append]; rfl
    obtain ⟨t, e⟩ := foldl_typ_ent (Flow.ofConfiguration C verts) R'
      (step (Flow.ofConfiguration C verts)
        (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) g) g c.h_not_rest
    refine ⟨by rw [split]; exact t, ?_⟩
    rw [split, e]; simp [step]
  have irr : ∀ {g}, g ∈ O → (K.typ g = .irreducible ↔ K.ent g ≠ []) := by
    intro g gO
    obtain ⟨done, R', eq⟩ := List.append_of_mem gO
    obtain ⟨typEq, entEq⟩ := fin gO done R' eq
    rw [typEq, step_typ_irreducible_iff, ← entEq]
  refine ⟨irr hO, ?_, ?_, ?_⟩
  · obtain ⟨done, R', eq⟩ := List.append_of_mem hO
    exact header_iff_configuration C verts edgeIn parentIn memO sort eq
  · obtain ⟨done, R', eq⟩ := List.append_of_mem hO
    obtain ⟨b1, b2, b3, b4⟩ := body_header_characterization C verts edgeIn parentIn memO sort eq
    rw [(fin hO done R' eq).1, b4]
    have : (seeds (Flow.ofConfiguration C verts)
        (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) h = []) ↔
        ∀ v, C.edge v h → v ≠ h → ¬ C.jungle.Anc h v := by
      have := not_congr (b2.symm)
      constructor
      · intro s v e vne a
        exact this.mp (fun hne => hne s) ⟨v, e, vne, a⟩
      · intro all
        exact Classical.byContradiction fun hne =>
          let ⟨v, e, vne, a⟩ := b2.mpr hne
          all v e vne a
    rw [this, ofConfiguration_edge]
  · exact List.countP_congr (fun v vO => by simpa using irr vO)

end LNF.Irreducible
