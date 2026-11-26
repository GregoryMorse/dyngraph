module

public import LNF.Irreducible.CollapseJungle

public section

/-! Chain identity (`irred:lem:chainid`) and collapsed predecessors (`irred:cor:collapsed`).

The committed header map of the collapse is `K.hdr`; the committed chain of `v` is the
set of `h` with `Chain K v h` (the iterates of `K.hdr`).  The stages whose transitive body
contains `v` are exactly the chain elements other than `v`, innermost first, and chains
are suffix coherent. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem chain_mem {st : CState} {O : List Nat}
    (hp : ∀ v p, st.hdr v = some p → p ∈ O) {v c : Nat} (ch : Chain st v c) (vO : v ∈ O) :
    c ∈ O := by
  induction ch with
  | refl _ => exact vO
  | step e _ ih => exact ih (hp _ _ e)

/-- Chain identity: for `h ≠ v`, `h` lies on `v`'s committed chain iff `v ∈ R_h(G)`; the innermost
element is `H[v]`, and `H[v] = none` iff no stage contains `v`; chains are suffix coherent. -/
theorem chain_identity (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {v : Nat} (vO : v ∈ O) :
    let K := collapse (Flow.ofConfiguration C verts) O
    -- membership in the chain = membership in the stage's body
    (∀ h, h ∈ O → h ≠ v →
      (Chain K v h ↔ LNF.LocalBody C.edge (C.jungle.Anc h) h v)) ∧
    -- some stage contains `v` iff the chain is nonempty; the innermost element is `H[v]`
    (K.hdr v = none ↔ ∀ h ∈ O, h ≠ v → ¬ Chain K v h) ∧
    (∀ p, K.hdr v = some p → Chain K v p ∧ p ≠ v ∧
      ∀ h, h ≠ v → Chain K v h → Chain K p h) ∧
    -- suffix coherence
    (∀ c, Chain K v c → ∀ h, (Chain K v h ∧ ¬ Chain K h c) ↔ (Chain K c h ∧ h ≠ c)) := by
  intro K
  obtain ⟨lam1, lam2, _, lam4⟩ := laminarity C verts edgeIn parentIn memO sort
  have tb := fun h (hO : h ∈ O) =>
    transitive_body_configuration C verts edgeIn parentIn memO sort hO vO
  refine ⟨fun h hO _ => (tb h hO), ?_, ?_, ?_⟩
  · constructor
    · intro hn h hO hne ch
      cases ch with
      | refl _ => exact hne rfl
      | step e' _ => rw [hn] at e'; cases e'
    · intro all
      cases hd : K.hdr v with
      | none => rfl
      | some p =>
        obtain ⟨_, _, pO⟩ := lam1 v p hd
        obtain ⟨anc, ne, _⟩ := lam1 v p hd
        exact absurd (Chain.step hd (Chain.refl p)) (all p pO ne)
  · intro p hp
    obtain ⟨_, ne, _⟩ := lam1 v p hp
    refine ⟨Chain.step hp (Chain.refl p), ne, ?_⟩
    intro h _ ch
    cases ch with
    | refl _ => exact absurd rfl ‹_›
    | step e' r => rw [hp] at e'; cases e'; exact r
  · intro c cv h
    constructor
    · rintro ⟨vh, nh⟩
      rcases Chain.comparable cv vh with a | a
      · refine ⟨a, fun e => nh ?_⟩
        rw [e]; exact Chain.refl c
      · exact absurd a nh
    · rintro ⟨ch, ne⟩
      refine ⟨Chain.trans cv ch, fun hc => ne ?_⟩
      have cO : c ∈ O := chain_mem (fun v p e => (lam1 v p e).2.2) cv vO
      exact (lam4 c h cO ch hc).symm

/-- Collapsed predecessors (`cor:collapsed`): the external in-edges of the group
`{g} ∪ TB(g)` (sources outside `T(g)`) are the outside predecessors of `g` together with the
records of `g`; edges into `g` from inside `T(g)` are the (skipped) back edges. -/
theorem collapsed_predecessors (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g : Nat} (gO : g ∈ O) (w u : Nat) (uO : u ∈ O) :
    let K := collapse (Flow.ofConfiguration C verts) O
    ((Chain K u g ∧ C.edge w u ∧ ¬ C.jungle.Anc g w) ↔
      ((u = g ∧ C.edge w g ∧ ¬ C.jungle.Anc g w) ∨ (w, u) ∈ K.ent g)) ∧
    (C.edge w g → C.jungle.Anc g w → ¬ (w, g) ∈ K.ent g) := by
  intro K
  have rid := record_identity_chain C verts edgeIn parentIn memO sort gO uO (w := w)
  refine ⟨⟨fun ⟨ch, e, o⟩ => ?_, fun h => ?_⟩, fun _ a hm => ?_⟩
  · by_cases ug : u = g
    · exact Or.inl ⟨ug, ug ▸ e, o⟩
    · exact Or.inr (rid.mpr ⟨ug, ch, e, o⟩)
  · rcases h with ⟨ug, e, o⟩ | hm
    · subst ug; exact ⟨Chain.refl _, e, o⟩
    · obtain ⟨_, ch, e, o⟩ := rid.mp hm
      exact ⟨ch, e, o⟩
  · have := (record_identity_chain C verts edgeIn parentIn memO sort gO gO (w := w)).mp hm
    exact this.1 rfl

end LNF.Irreducible
