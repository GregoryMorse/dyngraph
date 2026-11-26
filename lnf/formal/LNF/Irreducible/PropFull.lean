module

public import LNF.Irreducible.Propagate

public section

/-! `propagateIrreducible` without its early return (`irred:lem:kappa` (iii), the chain-prefix
closure).

`propagate` stops as soon as the pair `(v,w)` is already present at the current head.  Written
without that stop (`propFull`: the walk continues to the first ancestor of `w` or the root), it
writes the whole chain every time.  When the state is *prefix closed* for `(v,w)` (a present pair at
`h` comes with the type mark, the copied inner records, and the pair at the next header unless that
header already contains `w`), the two programs commit the same state: the early return is a pure
shortcut.  This is what lets the claim action be treated as an additive write of the whole chain. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- `propagate` without the early return on a present pair. -/
noncomputable def propFull (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → Option Nat × MState
  | 0, h, ms => (h, ms)
  | _ + 1, none, ms => (none, ms)
  | n + 1, some h, ms =>
    if anc h w = true then (some h, ms)
    else propFull anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

section
variable (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat)

/-- Prefix closure of `(v,w)` for a walk currently at `front`: a present pair carries its type
mark and inner records, and is present at the next header (not yet reached by the walk) unless that
header contains `w`. -/
@[expose] def Pfx (ms : MState) (front : Option Nat) : Prop :=
  ∀ h, ms.ent h v w →
    ms.typ h = .irreducible ∧ (∀ e f, ms.ent v e f → anc h f = false → ms.ent h e f) ∧
    ∀ h', hdr h = some h' → anc h' w = false → some h' ≠ front → ms.ent h' v w

theorem markIrr_self (ms : MState) (h : Nat) (t : ms.typ h = .irreducible) : markIrr ms h = ms := by
  unfold markIrr
  congr
  funext u
  by_cases e : u = h
  · rw [if_pos e, e, t]
  · rw [if_neg e]

theorem addRecs_self (ms : MState) (h : Nat) (t : ms.typ h = .irreducible)
    (p : ms.ent h v w) (cp : ∀ e f, ms.ent v e f → anc h f = false → ms.ent h e f) :
    addRecs anc ms (markIrr ms h) h v w = ms := by
  rw [markIrr_self ms h t]
  unfold addRecs
  congr
  funext h' e f
  apply propext
  constructor
  · rintro (c | ⟨rfl, (⟨rfl, rfl⟩ | ⟨a, b⟩)⟩)
    · exact c
    · exact p
    · exact cp e f a b
  · exact Or.inl

/-- From a prefix closed state, running the full walk changes nothing. -/
theorem propFull_fix (hirr : ∀ h, hdr h ≠ some h) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), Pfx anc hdr v w ms hh →
      (∀ h, hh = some h → anc h w = false → ms.ent h v w) →
      (propFull anc hdr v w n hh ms).2 = ms := by
  intro n
  induction n with
  | zero => intro hh ms _ _; rfl
  | succ n ih =>
    intro hh ms P pre
    cases hh with
    | none => rfl
    | some h =>
      by_cases a : anc h w = true
      · simp [propFull, a]
      · have a' : anc h w = false := by simpa using a
        have pr := pre h rfl a'
        obtain ⟨t, cp, nx⟩ := P h pr
        simp only [propFull, a, if_false]
        rw [addRecs_self anc v w ms h t pr cp]
        refine ih (hdr h) ms ?_ ?_
        · intro h2 e2
          obtain ⟨t2, cp2, nx2⟩ := P h2 e2
          refine ⟨t2, cp2, fun h' hh' ah' ne => ?_⟩
          by_cases e : some h' = some h
          · have : h' = h := Option.some.inj e
            rw [this]; exact pr
          · exact nx2 h' hh' ah' e
        · intro h' hh' ah'
          have hne : some h' ≠ some h := by
            intro e
            have : h' = h := Option.some.inj e
            exact hirr h (this ▸ hh')
          exact nx h' hh' ah' hne

/-- **The early return is a shortcut.**  On a prefix closed state `propagate` and the full walk
commit the same state. -/
theorem propagate_eq_full (hirr : ∀ h, hdr h ≠ some h) (hvn : ∀ h h', hdr h = some h' → h' ≠ v) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), Pfx anc hdr v w ms hh →
      (∀ h, hh = some h → h ≠ v) →
      (propagate anc hdr v w n hh ms).2 = (propFull anc hdr v w n hh ms).2 := by
  intro n
  induction n with
  | zero => intro hh ms _ _; rfl
  | succ n ih =>
    intro hh ms P hv
    cases hh with
    | none => rfl
    | some h =>
      by_cases a : anc h w = true
      · simp [propagate, propFull, a]
      · have a' : anc h w = false := by simpa using a
        by_cases pr : ms.ent h v w
        · obtain ⟨t, cp, nx⟩ := P h pr
          have e1 : propagate anc hdr v w (n + 1) (some h) ms = (some h, markIrr ms h) := by
            simp [propagate, a', pr]
          have e2 : propFull anc hdr v w (n + 1) (some h) ms =
              propFull anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w) := by
            simp [propFull, a']
          rw [e1, e2, addRecs_self anc v w ms h t pr cp, markIrr_self ms h t]
          symm
          refine propFull_fix anc hdr v w hirr n (hdr h) ms ?_ ?_
          · intro h2 e2
            obtain ⟨t2, cp2, nx2⟩ := P h2 e2
            refine ⟨t2, cp2, fun h' hh' ah' ne => ?_⟩
            by_cases e : some h' = some h
            · have : h' = h := Option.some.inj e
              rw [this]; exact pr
            · exact nx2 h' hh' ah' e
          · intro h' hh' ah'
            have hne : some h' ≠ some h := by
              intro e
              have : h' = h := Option.some.inj e
              exact hirr h (this ▸ hh')
            have := nx h' hh' ah' hne
            exact this
        · simp only [propagate, propFull, a, if_false, pr]
          have hvh : h ≠ v := hv h rfl
          refine ih (hdr h) _ ?_ ?_
          · -- prefix closure is preserved by one write
            have srcEq : ∀ e f, (addRecs anc ms (markIrr ms h) h v w).ent v e f ↔ ms.ent v e f := by
              intro e f
              show (ms.ent v e f ∨ (v = h ∧ _)) ↔ _
              constructor
              · rintro (c | ⟨e1, _⟩)
                · exact c
                · exact absurd e1.symm hvh
              · exact Or.inl
            intro h2 e2
            have e2' : ms.ent h2 v w ∨ h2 = h := by
              change (ms.ent h2 v w ∨ (h2 = h ∧ ((v = v ∧ w = w) ∨ _))) at e2
              rcases e2 with c | ⟨r, _⟩
              · exact Or.inl c
              · exact Or.inr r
            rcases e2' with old | rfl
            · obtain ⟨t2, cp2, nx2⟩ := P h2 old
              refine ⟨?_, ?_, ?_⟩
              · show (markIrr ms h).typ h2 = _
                unfold markIrr
                by_cases e : h2 = h
                · simp [e]
                · simp [e, t2]
              · intro e f ef af
                exact Or.inl (cp2 e f ((srcEq e f).mp ef) af)
              · intro h' hh' ah' ne
                by_cases e : h' = h
                · subst e
                  exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                · exact Or.inl (nx2 h' hh' ah' (fun e' => e (Option.some.inj e')))
            · refine ⟨?_, ?_, ?_⟩
              · show (markIrr ms h2).typ h2 = _
                simp [markIrr]
              · intro e f ef af
                exact Or.inr ⟨rfl, Or.inr ⟨(srcEq e f).mp ef, af⟩⟩
              · intro h' hh' ah' ne
                exact absurd (by rw [hh']) ne
          · intro h' e
            exact hvn h h' e
end

end LNF.Irreducible
