module

public import LNF.Irreducible.StateModel
import LNF.Irreducible.InsSetting
import LNF.Irreducible.ForestInvariants

public section

/-! The representation-size parameter `R` (`irred:inline:record_size_definition`) and the upper
bound `R ≤ n·m` of `prop:space`.

`R` counts the distinct (header, entry vertex, external predecessor) incidences of the maintained
record map, i.e. the pairs in the collapse's `ent` over all stages. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- All ordered pairs of vertices. -/
@[expose] def pairs (verts : List Nat) : List (Nat × Nat) :=
  verts.flatMap (fun a => verts.map (fun b => (a, b)))

theorem mem_pairs {verts : List Nat} {a b : Nat} : (a, b) ∈ pairs verts ↔ a ∈ verts ∧ b ∈ verts := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

open Classical in
/-- Number of recorded incidences at one stage: pairs `(w, u)` of vertices that the stage
records. -/
@[expose] noncomputable def recCount (K : CState) (verts : List Nat) (h : Nat) : Nat :=
  (pairs verts).countP (fun p => decide (p ∈ K.ent h))

/-- The representation size `R = Σ_h Σ_v |ℰ_h(v)|`. -/
@[expose] noncomputable def recSize (K : CState) (verts O : List Nat) : Nat :=
  (O.map (recCount K verts)).sum

open Classical in
/-- The number of edges `m` of a configuration over `verts`. -/
@[expose] noncomputable def edgeCount (C : NConf Nat) (verts : List Nat) : Nat :=
  (pairs verts).countP (fun p => decide (C.edge p.1 p.2))

section
variable {C : NConf Nat} {verts O : List Nat}

/-- Every stage records at most `m` incidences: a record is an edge. -/
theorem recCount_le (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {h : Nat} (hO : h ∈ O) :
    recCount (KK C verts O) verts h ≤ edgeCount C verts := by
  classical
  unfold recCount edgeCount
  apply List.countP_mono_left
  intro p _ m
  have := (records_exact C verts edgeIn parentIn memO sort hO).1 p.1 p.2
  have r := this.mp (by simpa using m)
  simpa using r.2.2.1

/-- `R ≤ n·m`. -/
theorem recSize_le (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    recSize (KK C verts O) verts O ≤ O.length * edgeCount C verts := by
  unfold recSize
  have : ∀ (l : List Nat), (∀ h ∈ l, h ∈ O) →
      (l.map (recCount (KK C verts O) verts)).sum ≤ l.length * edgeCount C verts := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro sub
      have ha := recCount_le edgeIn parentIn memO sort (sub a List.mem_cons_self)
      have := ih (fun h hh => sub h (List.mem_cons_of_mem _ hh))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.succ_mul]; omega
  exact this O (fun h hh => hh)

/-- Zero records: `R = 0` exactly when no stage is irreducible. -/
theorem recSize_zero_iff (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    recSize (KK C verts O) verts O = 0 ↔
      ∀ h ∈ O, (KK C verts O).typ h ≠ .irreducible := by
  classical
  have ent_iff : ∀ h ∈ O, recCount (KK C verts O) verts h = 0 ↔ (KK C verts O).ent h = [] := by
    intro h hO
    unfold recCount
    rw [List.countP_eq_zero]
    constructor
    · intro H
      apply Classical.byContradiction
      intro ne
      obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
      have r := (records_exact C verts edgeIn parentIn memO sort hO).1 w u |>.mp m
      have wv := (edgeIn w u r.2.2.1).1
      have uv := (edgeIn w u r.2.2.1).2
      exact absurd (by simpa using m) (H (w, u) (mem_pairs.mpr ⟨wv, uv⟩))
    · intro e p _ hp
      rw [e] at hp
      simp at hp
  unfold recSize
  have sum0 : ∀ (l : List Nat), (∀ h ∈ l, h ∈ O) →
      ((l.map (recCount (KK C verts O) verts)).sum = 0 ↔
        ∀ h ∈ l, recCount (KK C verts O) verts h = 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro sub
      simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
      rw [Nat.add_eq_zero_iff, ih (fun h hh => sub h (List.mem_cons_of_mem _ hh))]
  rw [sum0 O (fun h hh => hh)]
  constructor
  · intro H h hO t
    have e := (ent_iff h hO).mp (H h hO)
    have := ((types_counts_exact C verts edgeIn parentIn memO sort hO).1).mp t
    exact this e
  · intro H h hO
    apply (ent_iff h hO).mpr
    apply Classical.byContradiction
    intro ne
    exact H h hO (((types_counts_exact C verts edgeIn parentIn memO sort hO).1).mpr ne)

end

end LNF.Irreducible
