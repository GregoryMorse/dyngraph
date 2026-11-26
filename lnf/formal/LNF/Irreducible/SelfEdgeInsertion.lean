module

public import LNF.Irreducible.MarkingCollapse

public section

/-! The `x = y` (self-edge) branch of the insertion dispatch (`alg:inc-driver`): adding a self
edge at `x` never changes `back`/`plain`/`anc` (both back-edge and non-back-edge classification
explicitly exclude `w = u`), so the whole collapse construction is invariant at every vertex
except possibly `x`'s own type. -/

set_option autoImplicit false

namespace LNF.Irreducible

open Classical

/-- The flow with `edge x x` set to `val`; nothing else changes. Instantiated at `val = true`
for a self-edge insertion, `val = false` for a self-edge removal. -/
@[expose] def Flow.setSelf (G : Flow) (x : Nat) (val : Bool) : Flow :=
  { G with edge := fun a b => if a = x ∧ b = x then val else G.edge a b }

/-- The flow with an added self edge at `x`; nothing else changes. -/
@[expose] def Flow.insertSelf (G : Flow) (x : Nat) : Flow := G.setSelf x true

/-- The flow with the self edge at `x` removed; nothing else changes. -/
@[expose] def Flow.removeSelf (G : Flow) (x : Nat) : Flow := G.setSelf x false

theorem setSelf_anc (G : Flow) (x : Nat) (val : Bool) (a b : Nat) :
    (G.setSelf x val).anc a b = G.anc a b := rfl

theorem setSelf_verts (G : Flow) (x : Nat) (val : Bool) : (G.setSelf x val).verts = G.verts := rfl

theorem insertSelf_anc (G : Flow) (x a b : Nat) :
    (G.insertSelf x).anc a b = G.anc a b := setSelf_anc G x true a b

theorem insertSelf_verts (G : Flow) (x : Nat) : (G.insertSelf x).verts = G.verts :=
  setSelf_verts G x true

theorem setSelf_edge_of_ne (G : Flow) (x : Nat) (val : Bool) (w u : Nat) (ne : w ≠ x ∨ u ≠ x) :
    (G.setSelf x val).edge w u = G.edge w u := by
  unfold Flow.setSelf
  rcases ne with h | h
  · simp [h]
  · simp [h]

theorem insertSelf_edge_of_ne (G : Flow) (x w u : Nat) (ne : w ≠ x ∨ u ≠ x) :
    (G.insertSelf x).edge w u = G.edge w u :=
  setSelf_edge_of_ne G x true w u ne

/-- A pair with `w ≠ u` cannot both equal `x`. -/
theorem ne_or_ne_of_ne {x w u : Nat} (e : w ≠ u) : w ≠ x ∨ u ≠ x := by
  rcases em (w = x) with hw | hw
  · exact Or.inr (fun hu => e (hw.trans hu.symm))
  · exact Or.inl hw

theorem setSelf_back (G : Flow) (x : Nat) (val : Bool) (w u : Nat) :
    (G.setSelf x val).back w u = G.back w u := by
  unfold Flow.back
  rw [setSelf_anc]
  by_cases e : w = u
  · subst e; simp
  · rw [setSelf_edge_of_ne G x val w u (ne_or_ne_of_ne e)]

theorem setSelf_plain (G : Flow) (x : Nat) (val : Bool) (w u : Nat) :
    (G.setSelf x val).plain w u = G.plain w u := by
  unfold Flow.plain
  rw [setSelf_anc]
  by_cases e : w = u
  · subst e; simp
  · rw [setSelf_edge_of_ne G x val w u (ne_or_ne_of_ne e)]

theorem insertSelf_back (G : Flow) (x w u : Nat) :
    (G.insertSelf x).back w u = G.back w u := setSelf_back G x true w u

theorem insertSelf_plain (G : Flow) (x w u : Nat) :
    (G.insertSelf x).plain w u = G.plain w u := setSelf_plain G x true w u

theorem uni_congr {G G' : Flow} (hv : G.verts = G'.verts) : uni G = uni G' := by
  unfold uni
  rw [hv]

/-- `derived` depends only on `rho`/`ent`, `plain`, and `anc`. -/
theorem derived_congr {G G' : Flow} (hp : ∀ w u, G.plain w u = G'.plain w u)
    (ha : ∀ a b, G.anc a b = G'.anc a b) (hv : G.verts = G'.verts)
    {st st' : CState} (hr : ∀ v, st.rho v = st'.rho v) (he : ∀ v, st.ent v = st'.ent v)
    (h : Nat) (items : List Item) : derived G st h items = derived G' st' h items := by
  unfold derived
  apply congrArg (List.flatMap · items)
  funext it
  cases it with
  | r _ _ => rfl
  | b u =>
    dsimp only
    have left : (G.verts.filter fun w => G.plain w u) = (G'.verts.filter fun w => G'.plain w u) := by
      rw [hv]
      apply List.filter_congr
      intro w _
      exact hp w u
    have right : st.ent u = st'.ent u := he u
    have f1 : (fun w => if G.anc h (st.rho w) && st.rho w != h then [Item.b (st.rho w)]
        else if !G.anc h (st.rho w) then [Item.r w u] else ([] : List Item)) =
        (fun w => if G'.anc h (st'.rho w) && st'.rho w != h then [Item.b (st'.rho w)]
        else if !G'.anc h (st'.rho w) then [Item.r w u] else ([] : List Item)) := by
      funext w
      rw [hr w, ha h (st'.rho w)]
    have f2 : (fun p : Nat × Nat => if !G.anc h p.1 then [Item.r p.1 p.2]
        else if st.rho p.1 != h then [Item.b (st.rho p.1)] else ([] : List Item)) =
        (fun p : Nat × Nat => if !G'.anc h p.1 then [Item.r p.1 p.2]
        else if st'.rho p.1 != h then [Item.b (st'.rho p.1)] else ([] : List Item)) := by
      funext p
      rw [hr p.1, ha h p.1]
    rw [left, right, f1, f2]

theorem closureIter_congr {G G' : Flow} (hb : ∀ w u, G.back w u = G'.back w u)
    (hp : ∀ w u, G.plain w u = G'.plain w u) (ha : ∀ a b, G.anc a b = G'.anc a b)
    (hv : G.verts = G'.verts) {st st' : CState} (hr : ∀ v, st.rho v = st'.rho v)
    (he : ∀ v, st.ent v = st'.ent v) (h : Nat) (n : Nat) :
    closureIter G st h n = closureIter G' st' h n := by
  induction n with
  | zero =>
    unfold closureIter seeds
    have same : (G.verts.filter fun v => G.back v h) = (G'.verts.filter fun v => G'.back v h) := by
      rw [hv]
      apply List.filter_congr
      intro v _
      exact hb v h
    rw [same, funext hr]
  | succ n ih =>
    unfold closureIter
    rw [ih, derived_congr hp ha hv hr he h (closureIter G' st' h n)]

theorem closure_congr {G G' : Flow} (hb : ∀ w u, G.back w u = G'.back w u)
    (hp : ∀ w u, G.plain w u = G'.plain w u) (ha : ∀ a b, G.anc a b = G'.anc a b)
    (hv : G.verts = G'.verts) {st st' : CState} (hr : ∀ v, st.rho v = st'.rho v)
    (he : ∀ v, st.ent v = st'.ent v) (h : Nat) :
    closure G st h = closure G' st' h := by
  unfold closure
  rw [uni_congr hv]
  exact closureIter_congr hb hp ha hv hr he h _

/-- The step-local invariant: given agreeing `rho`/`ent`/`hdr` everywhere, and `typ` agreeing off
`x`, one step of the construction (over `G.setSelf x val` vs `G`) preserves all four. -/
theorem setSelf_step_inv (G : Flow) (x : Nat) (val : Bool) (h : Nat) {st st' : CState}
    (hr : ∀ v, st'.rho v = st.rho v) (hh : ∀ v, st'.hdr v = st.hdr v)
    (he : ∀ v, st'.ent v = st.ent v) (ht : ∀ v, v ≠ x → st'.typ v = st.typ v) :
    (∀ v, (step (G.setSelf x val) st' h).rho v = (step G st h).rho v) ∧
    (∀ v, (step (G.setSelf x val) st' h).hdr v = (step G st h).hdr v) ∧
    (∀ v, (step (G.setSelf x val) st' h).ent v = (step G st h).ent v) ∧
    (∀ v, v ≠ x → (step (G.setSelf x val) st' h).typ v = (step G st h).typ v) := by
  have hc : closure (G.setSelf x val) st' h = closure G st h :=
    closure_congr (setSelf_back G x val) (setSelf_plain G x val) (setSelf_anc G x val)
      (setSelf_verts G x val) hr he h
  unfold step
  rw [hc]
  refine ⟨fun v => by simp only [hr v], fun v => by simp only [hh v], fun v => by simp only [he v], ?_⟩
  intro v nvx
  by_cases e : v = h
  · subst e
    have hself : (G.setSelf x val).edge v v = G.edge v v :=
      setSelf_edge_of_ne G x val v v (Or.inl nvx)
    simp only [beq_self_eq_true, ite_true, hself]
  · have hne : (v == h) = false := by simpa using e
    simp only [hne, Bool.false_eq_true, ite_false]
    exact ht v nvx

/-- `collapse` is invariant under setting the self edge at `x`, except possibly `x`'s own type. -/
theorem setSelf_collapse_frame (G : Flow) (x : Nat) (val : Bool) (order : List Nat) :
    (∀ v, (collapse (G.setSelf x val) order).rho v = (collapse G order).rho v) ∧
    (∀ v, (collapse (G.setSelf x val) order).hdr v = (collapse G order).hdr v) ∧
    (∀ v, (collapse (G.setSelf x val) order).ent v = (collapse G order).ent v) ∧
    (∀ v, v ≠ x → (collapse (G.setSelf x val) order).typ v = (collapse G order).typ v) := by
  suffices gen : ∀ (order : List Nat) (st st' : CState),
      (∀ v, st'.rho v = st.rho v) → (∀ v, st'.hdr v = st.hdr v) → (∀ v, st'.ent v = st.ent v) →
      (∀ v, v ≠ x → st'.typ v = st.typ v) →
      (∀ v, (order.foldl (step (G.setSelf x val)) st').rho v = (order.foldl (step G) st).rho v) ∧
      (∀ v, (order.foldl (step (G.setSelf x val)) st').hdr v = (order.foldl (step G) st).hdr v) ∧
      (∀ v, (order.foldl (step (G.setSelf x val)) st').ent v = (order.foldl (step G) st).ent v) ∧
      (∀ v, v ≠ x → (order.foldl (step (G.setSelf x val)) st').typ v = (order.foldl (step G) st).typ v)
    from gen order CState.init CState.init (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  intro order
  induction order with
  | nil => intro st st' hr hh he ht; exact ⟨hr, hh, he, ht⟩
  | cons a t ih =>
    intro st st' hr hh he ht
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨sr, sh, se, st2⟩ := setSelf_step_inv G x val a hr hh he ht
    exact ih (step G st a) (step (G.setSelf x val) st' a) sr sh se st2

/-- `collapse` is invariant under a self-edge insertion at `x`, except possibly `x`'s own type. -/
theorem insertSelf_collapse_frame (G : Flow) (x : Nat) (order : List Nat) :
    (∀ v, (collapse (G.insertSelf x) order).rho v = (collapse G order).rho v) ∧
    (∀ v, (collapse (G.insertSelf x) order).hdr v = (collapse G order).hdr v) ∧
    (∀ v, (collapse (G.insertSelf x) order).ent v = (collapse G order).ent v) ∧
    (∀ v, v ≠ x → (collapse (G.insertSelf x) order).typ v = (collapse G order).typ v) :=
  setSelf_collapse_frame G x true order

/-- `collapse` is invariant under a self-edge removal at `x`, except possibly `x`'s own type. -/
theorem removeSelf_collapse_frame (G : Flow) (x : Nat) (order : List Nat) :
    (∀ v, (collapse (G.removeSelf x) order).rho v = (collapse G order).rho v) ∧
    (∀ v, (collapse (G.removeSelf x) order).hdr v = (collapse G order).hdr v) ∧
    (∀ v, (collapse (G.removeSelf x) order).ent v = (collapse G order).ent v) ∧
    (∀ v, v ≠ x → (collapse (G.removeSelf x) order).typ v = (collapse G order).typ v) :=
  setSelf_collapse_frame G x false order

end LNF.Irreducible
