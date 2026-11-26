module

public import LNF.Irreducible.NoopState
import LNF.Irreducible.ForestInvariants

public section

/-! The self-edge case of the update drivers (`irred:inline:self_case`): inserting or deleting a
self edge `(x, x)` changes no header, no record and no body; the only change is the type of
`x`, which toggles between `NONHEADER` and `SELF` when `x` is not a loop. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {verts O : List Nat}

/-- Reachability inside a relation does not depend on its diagonal. -/
theorem reach_diag {E F : Nat → Nat → Prop} {P : Nat → Prop}
    (agree : ∀ a b, a ≠ b → (E a b ↔ F a b)) {a b : Nat}
    (r : Reach (inside E P) a b) : Reach (inside F P) a b := by
  induction r with
  | refl => exact Reach.refl
  | @tail z t _ e ih =>
    by_cases zt : z = t
    · subst zt; exact ih
    · exact Reach.tail ih ⟨e.1, e.2.1, (agree z t zt).mp e.2.2⟩

theorem body_diag {E F : Nat → Nat → Prop} {P : Nat → Prop} {h w : Nat}
    (agree : ∀ a b, a ≠ b → (E a b ↔ F a b)) (l : LocalBody E P h w) : LocalBody F P h w :=
  ⟨l.1, reach_diag agree l.2⟩

private theorem loop_key' (t t' : LoopType) (h1 : t = .irreducible ↔ t' = .irreducible)
    (h2 : (t = .reducible ∨ t = .irreducible) ↔ (t' = .reducible ∨ t' = .irreducible))
    (h3 : t = .self ↔ t' = .self) : t = t' := by
  cases t <;> cases t' <;> simp_all

/-- Self-edge update between `C` and `C'` that differ at most on `(x, x)`: headers, records and
bodies agree, types agree away from `x`, and `x` toggles between `SELF` and `NONHEADER` when it
is not a loop. `hx` says the self edge is present in `C'` and absent from `C` when `ins`, and the
reverse otherwise. -/
theorem self_state (C C' : NConf Nat) (x : Nat)
    (hj : C'.jungle = C.jungle)
    (agree : ∀ a b, a ≠ b → (C'.edge a b ↔ C.edge a b))
    (agree2 : ∀ a b, (a, b) ≠ (x, x) → (C'.edge a b ↔ C.edge a b))
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (edgeIn' : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ w, (collapse (Flow.ofConfiguration C' verts) O).hdr w =
      (collapse (Flow.ofConfiguration C verts) O).hdr w) ∧
    (∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration C' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent h) ∧
    (∀ h ∈ O, h ≠ x → (collapse (Flow.ofConfiguration C' verts) O).typ h =
      (collapse (Flow.ofConfiguration C verts) O).typ h) ∧
    (x ∈ O → (∃ u, u ≠ x ∧ LocalBody C.edge (C.jungle.Anc x) x u) →
      (collapse (Flow.ofConfiguration C' verts) O).typ x =
        (collapse (Flow.ofConfiguration C verts) O).typ x) ∧
    (x ∈ O → C'.edge x x → (¬ ∃ u, u ≠ x ∧ LocalBody C.edge (C.jungle.Anc x) x u) →
      (collapse (Flow.ofConfiguration C' verts) O).typ x = .self) ∧
    (x ∈ O → ¬ C'.edge x x → (¬ ∃ u, u ≠ x ∧ LocalBody C.edge (C.jungle.Anc x) x u) →
      (collapse (Flow.ofConfiguration C' verts) O).typ x = .nonheader) := by
  have hanc : C'.jungle.Anc = C.jungle.Anc := by rw [hj]
  have parentIn' : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts := by
    rw [hj]; exact parentIn
  have sort' : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)) := by
    rw [hj]; exact sort
  have hb : ∀ h w, LocalBody C'.edge (C.jungle.Anc h) h w ↔ LocalBody C.edge (C.jungle.Anc h) h w :=
    fun h w => ⟨body_diag agree, body_diag (fun a b ab => (agree a b ab).symm)⟩
  have hr : ∀ h w u, (LocalBody C'.edge (C.jungle.Anc h) h u ∧ u ≠ h ∧ C'.edge w u ∧
        ¬ C.jungle.Anc h w) ↔
      (LocalBody C.edge (C.jungle.Anc h) h u ∧ u ≠ h ∧ C.edge w u ∧ ¬ C.jungle.Anc h w) := by
    intro h w u
    by_cases d : (w, u) = (x, x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
      constructor
      · rintro ⟨lb, _, _, o⟩; exact absurd lb.1 o
      · rintro ⟨lb, _, _, o⟩; exact absurd lb.1 o
    · rw [agree2 w u d, hb h u]
  have hs : ∀ h, h ≠ x → (((∀ v, C'.edge v h → v ≠ h → ¬ C'.jungle.Anc h v) ∧ C'.edge h h) ↔
      ((∀ v, C.edge v h → v ≠ h → ¬ C.jungle.Anc h v) ∧ C.edge h h)) := by
    intro h hx
    have d1 : ∀ v, C'.edge v h ↔ C.edge v h := fun v =>
      agree2 v h (fun e => hx (Prod.mk.inj e).2)
    rw [hanc]
    exact ⟨fun ⟨a, b⟩ => ⟨fun v e vh => a v ((d1 v).mpr e) vh, (d1 h).mp b |> fun _ =>
      (agree2 h h (fun e => hx (Prod.mk.inj e).1)).mp b⟩,
      fun ⟨a, b⟩ => ⟨fun v e vh => a v ((d1 v).mp e) vh,
        (agree2 h h (fun e => hx (Prod.mk.inj e).1)).mpr b⟩⟩
  have G := noop_gen C C' (fun h => h ≠ x) edgeIn parentIn edgeIn' parentIn' memO sort sort' hanc
    hb hr hs
  have tc := fun {h} (hO : h ∈ O) => types_counts_exact C verts edgeIn parentIn memO sort hO
  have tc' := fun {h} (hO : h ∈ O) => types_counts_exact C' verts edgeIn' parentIn' memO sort' hO
  have loopIff : ∀ h, (∃ u, u ≠ h ∧ LocalBody C'.edge (C'.jungle.Anc h) h u) ↔
      (∃ u, u ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h u) := by
    intro h
    rw [hanc]
    exact ⟨fun ⟨u, a, b⟩ => ⟨u, a, (hb h u).mp b⟩, fun ⟨u, a, b⟩ => ⟨u, a, (hb h u).mpr b⟩⟩
  refine ⟨G.1, G.2.2, fun h hO hx => G.2.1 h hO hx, ?_, ?_, ?_⟩
  · intro xO lp
    have ent_ne : ((collapse (Flow.ofConfiguration C' verts) O).ent x ≠ []) ↔
        ((collapse (Flow.ofConfiguration C verts) O).ent x ≠ []) := by
      constructor
      · intro ne
        obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact List.ne_nil_of_mem ((G.2.2 x xO w u).mp m)
      · intro ne
        obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact List.ne_nil_of_mem ((G.2.2 x xO w u).mpr m)
    have l1 := (tc xO).2.1.mpr lp
    have l2 := (tc' xO).2.1.mpr ((loopIff x).mpr lp)
    refine loop_key' _ _ ?_ (iff_of_true l2 l1) ?_
    · rw [(tc' xO).1, (tc xO).1]; exact ent_ne
    · exact iff_of_false (fun h => by rcases l2 with l | l <;> (rw [h] at l; cases l))
        (fun h => by rcases l1 with l | l <;> (rw [h] at l; cases l))
  · intro xO ex nl
    rw [(tc' xO).2.2.1]
    refine ⟨fun v e vh a => nl ⟨v, vh, ?_⟩, ex⟩
    have e0 : C.edge v x := (agree v x vh).mp e
    rw [hanc] at a
    exact ⟨a, Reach.tail Reach.refl ⟨a, ancestor_refl' _ _, e0⟩⟩
  · intro xO nex nl
    have nl' : ¬ ((collapse (Flow.ofConfiguration C' verts) O).typ x = .reducible ∨
        (collapse (Flow.ofConfiguration C' verts) O).typ x = .irreducible) := fun h =>
      nl ((loopIff x).mp ((tc' xO).2.1.mp h))
    have ns : (collapse (Flow.ofConfiguration C' verts) O).typ x ≠ .self := fun h =>
      nex (((tc' xO).2.2.1.mp h).2)
    cases h : (collapse (Flow.ofConfiguration C' verts) O).typ x
    · rfl
    · exact absurd h ns
    · exact absurd (Or.inl h) nl'
    · exact absurd (Or.inr h) nl'

/-- Counting identity for a single changed slot. -/
theorem countP_swap {α : Type} (f g : α → Bool) (l : List α) (x : α) (nd : l.Nodup)
    (hx : x ∈ l) (agree : ∀ v ∈ l, v ≠ x → f v = g v) :
    l.countP f + (if g x = true then 1 else 0) = l.countP g + (if f x = true then 1 else 0) := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.countP_cons, List.countP_cons]
    by_cases ax : a = x
    · subst ax
      have : l.countP f = l.countP g :=
        List.countP_congr (fun v vl => by
          have := agree v (List.mem_cons_of_mem _ vl) (fun e => nd.1 (e ▸ vl))
          simp [this])
      rw [this]; omega
    · have hxl : x ∈ l := by
        rcases List.mem_cons.mp hx with e | m
        · exact absurd e.symm ax
        · exact m
      have fa := agree a (List.mem_cons_self) ax
      have := ih nd.2 hxl (fun v vl => agree v (List.mem_cons_of_mem _ vl))
      rw [fa]; omega

/-- Count transition of a one-slot type change: the new count of `t` is the old count minus one
if `x` was of type `t` plus one if it now is. -/
theorem self_counts {C C' : NConf Nat} {x : Nat}
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) (xO : x ∈ O)
    (same : ∀ h ∈ O, h ≠ x → (collapse (Flow.ofConfiguration C' verts) O).typ h =
      (collapse (Flow.ofConfiguration C verts) O).typ h) (t : LoopType) :
    O.countP (fun v => decide ((collapse (Flow.ofConfiguration C' verts) O).typ v = t)) +
        (if (collapse (Flow.ofConfiguration C verts) O).typ x = t then 1 else 0) =
      O.countP (fun v => decide ((collapse (Flow.ofConfiguration C verts) O).typ v = t)) +
        (if (collapse (Flow.ofConfiguration C' verts) O).typ x = t then 1 else 0) := by
  have nd : O.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact List.Pairwise.imp (fun {a b} (hab : C.jungle.pre (some b) < C.jungle.pre (some a)) e => by
      subst e; omega) sort
  have := countP_swap (fun v => decide ((collapse (Flow.ofConfiguration C' verts) O).typ v = t))
    (fun v => decide ((collapse (Flow.ofConfiguration C verts) O).typ v = t)) O x nd xO
    (fun v vO vx => by simp [same v vO vx])
  simpa using this

end

end LNF.Irreducible
