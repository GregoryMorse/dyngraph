module

public import LNF.Irreducible.Localization
public import LNF.Irreducible.CollapseJungle
import LNF.Irreducible.NJungle

public section

/-! Paper-shaped statements of `cor:affected` (insertion localization) and `cor:affecteddel`
(deletion localization), over a jungle `J` and edge relation `E`; `R_h(G)` is
`LocalBody E (J.Anc h) h`.  The record sets are linked to the actual collapse by
`ent_iff_records`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

universe u
variable {V : Type u}

/-- The actual collapse records equal the closed-form record set. -/
theorem ent_iff_records (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g w u : Nat} (gO : g ∈ O) (uO : u ∈ O) :
    (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent g ↔
      Records C.edge (C.jungle.Anc g) g w u := by
  rw [record_identity_configuration C verts edgeIn parentIn memO sort gO uO]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨b, a, c, d⟩
  · rintro ⟨b, a, c, d⟩; exact ⟨a, b, c, d⟩

/-- Insertion localization (`cor:affected`).  `J` is the common jungle (non-adopting
insertion), `E` the graph, `e = (x,y)` the inserted edge, `E' = E ∪ {e}`. -/
theorem insert_localization (J : NJungle V) (E : V → V → Prop) (x y : V) (h : V) :
    let P := J.Anc h
    let E' := insertEdge E x y
    -- bodies: unchanged unless `x ∈ T(h)` and `y ∈ R_h(G)`, in which case they grow by `K_h`
    ((¬ P x ∨ ¬ LocalBody E P h y) → ∀ w, LocalBody E' P h w ↔ LocalBody E P h w) ∧
    ((P x ∧ LocalBody E P h y) → ∀ w, LocalBody E' P h w ↔
      (LocalBody E P h w ∨ (P w ∧ Reach (inside E' P) w x))) ∧
    -- bodies differ only at stages containing `x` whose body contains `y`
    ((∃ w, LocalBody E' P h w ∧ ¬ LocalBody E P h w) → P x ∧ LocalBody E P h y) ∧
    -- the only possible new header is `y`, and only with `x ∈ T(y)`
    ((∀ w, LocalBody E P h w → w = h) → (∃ w, w ≠ h ∧ LocalBody E' P h w) → y = h ∧ P x) ∧
    -- no record is removed
    (∀ w u, Records E P h w u → Records E' P h w u) ∧
    -- source outside `T(h)`: an affected header gains exactly the pair `(x,y)`
    (LocalBody E P h y → y ≠ h → ¬ P x → ∀ w u,
      Records E' P h w u ↔ Records E P h w u ∨ (w = x ∧ u = y)) ∧
    -- source inside `T(h)`: new records are the outside predecessors of the new members
    (P x → LocalBody E P h y → ∀ w u, Records E' P h w u ↔
      (Records E P h w u ∨ (LocalBody E' P h u ∧ ¬ LocalBody E P h u ∧ u ≠ h ∧ E' w u ∧ ¬ P w))) ∧
    -- target outside the body: records unchanged
    (¬ LocalBody E P h y → ∀ w u, Records E' P h w u ↔ Records E P h w u) := by
  intro P E'
  refine ⟨fun c w => insert_body_unchanged c, fun ⟨px, hy⟩ w => insert_body_changed px hy,
    ?_, ?_, fun w u r => records_insert_mono r, fun hy yh ox w u => records_insert_delta hy yh ox,
    fun px hy w u => records_insert_delta_inside px hy,
    fun c w u => records_insert_unchanged c⟩
  · rintro ⟨w, new, old⟩
    by_cases c : P x ∧ LocalBody E P h y
    · exact c
    · have : ¬ P x ∨ ¬ LocalBody E P h y := by
        by_cases px : P x
        · exact Or.inr fun l => c ⟨px, l⟩
        · exact Or.inl px
      exact absurd ((insert_body_unchanged this).mp new) old
  · intro triv nontriv
    exact insert_new_header triv nontriv (ancestor_refl' J h)

/-- Deletion localization (`cor:affecteddel`).  `e = (x,y) ∈ E` is a non-tree edge; the jungle
is unchanged; `E' = E \ {e}`. -/
theorem delete_localization (J : NJungle V) (E : V → V → Prop) (x y : V) (h : V) :
    let P := J.Anc h
    let E' := removeEdge E x y
    -- unaffected stages keep their body
    ((¬ P x ∨ ¬ LocalBody E P h y) → ∀ w, LocalBody E' P h w ↔ LocalBody E P h w) ∧
    -- bodies only shrink; every leaver lies in the backward cone of `x`
    (∀ w, LocalBody E' P h w → LocalBody E P h w) ∧
    (∀ w, LocalBody E P h w → ¬ (P w ∧ Reach (inside E' P) w x) → LocalBody E' P h w) ∧
    -- a header dissolves exactly when the deleted edge was its last non-self back edge
    (((∃ u, u ≠ h ∧ LocalBody E P h u) ∧ (∀ u, LocalBody E' P h u → u = h)) ↔
      (y = h ∧ x ≠ h ∧ P x ∧ E x h ∧ ∀ v, v ≠ h → P v → ¬ E' v h)) ∧
    -- records only disappear
    (∀ w u, Records E' P h w u → Records E P h w u) ∧
    -- source outside `T(h)`: an affected header loses exactly the pair `(x,y)`
    (LocalBody E P h y → y ≠ h → ¬ P x → ∀ w u,
      Records E' P h w u ↔ Records E P h w u ∧ ¬ (w = x ∧ u = y)) ∧
    -- source inside `T(h)`: an affected header loses exactly the pairs of its leavers
    (P x → ∀ w u, (Records E P h w u ∧ ¬ Records E' P h w u) ↔
      (Records E P h w u ∧ ¬ LocalBody E' P h u)) ∧
    -- target outside the body: records unchanged
    (¬ LocalBody E P h y → ∀ w u, Records E' P h w u ↔ Records E P h w u) := by
  intro P E'
  exact ⟨fun c w => delete_body_unchanged c, fun w => localBody_remove_mono,
    fun w inb nl => delete_body_leavers inb nl, delete_dissolve (ancestor_refl' J h),
    fun w u r => records_remove_mono r, fun hy yh ox w u => records_remove_outside hy yh ox,
    fun px w u => records_remove_inside px, fun c w u => records_remove_unchanged c⟩

/-- Innermost-header characterization (used by `cor:affecteddel`): the committed header of `w`
is the innermost tree ancestor `h` of `w` with `w ∈ R_h \ {h}`, and is `none` exactly when there
is no such stage. -/
theorem hdr_innermost (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {w : Nat} (wO : w ∈ O) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (K.hdr w = none ↔ ∀ h ∈ O, ¬ (w ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h w)) ∧
    (∀ p, K.hdr w = some p → w ≠ p ∧ LNF.LocalBody C.edge (C.jungle.Anc p) p w ∧
      ∀ h ∈ O, w ≠ h → LNF.LocalBody C.edge (C.jungle.Anc h) h w → C.jungle.Anc h p) := by
  intro K
  obtain ⟨lam1, lam2, _, _⟩ := laminarity C verts edgeIn parentIn memO sort
  have some_case : ∀ p, K.hdr w = some p → w ≠ p ∧ LNF.LocalBody C.edge (C.jungle.Anc p) p w ∧
      ∀ h ∈ O, w ≠ h → LNF.LocalBody C.edge (C.jungle.Anc h) h w → C.jungle.Anc h p := by
    intro p e
    obtain ⟨anc1, ne1, pO⟩ := lam1 w p e
    refine ⟨fun q => ne1 q.symm, ?_, ?_⟩
    · exact (transitive_body_configuration C verts edgeIn parentIn memO sort pO wO).mp
        (Chain.step e (Chain.refl p))
    · intro h hO wne lb
      have ch := (transitive_body_configuration C verts edgeIn parentIn memO sort hO wO).mpr lb
      cases ch with
      | refl _ => exact absurd rfl wne
      | step e' r =>
        rw [e] at e'
        cases e'
        exact (lam2 _ _ pO r).1
  refine ⟨⟨fun hn h hO ⟨wne, lb⟩ => ?_, fun all => ?_⟩, some_case⟩
  · have ch := (transitive_body_configuration C verts edgeIn parentIn memO sort hO wO).mpr lb
    cases ch with
    | refl _ => exact wne rfl
    | step e' _ => rw [hn] at e'; cases e'
  · cases hd : K.hdr w with
    | none => rfl
    | some p =>
      obtain ⟨a, b, _⟩ := some_case p hd
      obtain ⟨_, _, pO⟩ := lam1 w p hd
      exact absurd ⟨a, b⟩ (all p pO)

end LNF.Irreducible
