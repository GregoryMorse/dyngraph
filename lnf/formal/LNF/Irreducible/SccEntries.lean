module

public import LNF.Irreducible.SccCore
import LNF.Irreducible.ForestInvariants

public section

/-! Entries from the core (`irred:thm:entries`): the entry vertices of a nontrivial top-level
SCC `S` are exactly `{m} ∪ dom(E_m)`, and for each entry `v ≠ m` the predecessors outside `S`
are exactly the records `E_m(v)`.  An entry is a member with a predecessor outside `S` in the
naugmented graph, whose virtual root is outside every `S`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem scc_pred_outside (C : NConf Nat) (S : Nat → Prop) {m : Nat} (hm : S m)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s))
    (mutu : ∀ a b, S a → S b → Reach C.edge a b)
    (maxi : ∀ a v, S a → Reach C.edge a v → Reach C.edge v a → S v)
    {s v : Nat} (sv : S v) (e : C.edge s v) (anc : C.jungle.Anc m s) : S s :=
  maxi m s hm
    (reach_mono (fun a b ⟨_, _, e⟩ => e) (tree_walk_inside C (ancestor_refl' C.jungle m) anc))
    (reach_trans (Reach.tail Reach.refl e) (mutu v m sv hm))

theorem scc_entry_identity (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (S : Nat → Prop) {m : Nat} (hm : S m) (mO : m ∈ O)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s))
    (mutu : ∀ a b, S a → S b → Reach C.edge a b)
    (maxi : ∀ a v, S a → Reach C.edge a v → Reach C.edge v a → S v) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (∀ v, (S v ∧ ∃ w : Option Nat, naugmented C.edge C.jungle w (some v) ∧
        ∀ s, w = some s → ¬ S s) ↔ (v = m ∨ ∃ w, (w, v) ∈ K.ent m)) ∧
    (∀ v, S v → v ≠ m → ∀ w, (C.edge w v ∧ ¬ S w) ↔ (w, v) ∈ K.ent m) := by
  intro K
  have charS := scc_charS C S hm minimal mutu maxi
  have inSub : ∀ s, S s → C.jungle.Anc m s :=
    scc_in_min_subtree' C (scc_walks_inside mutu maxi) hm minimal
  have sO : ∀ s, S s → s ∈ O := fun s ss => by
    by_cases e : s = m
    · rw [e]; exact mO
    · exact (memO s).mpr (reach_target_mem edgeIn (mutu m s hm ss) e)
  have recs := (records_exact C verts edgeIn parentIn memO sort mO).1
  have outer : ∀ v, S v → v ≠ m → ∀ w, C.edge w v → (¬ S w ↔ ¬ C.jungle.Anc m w) := by
    intro v sv _ w e
    constructor
    · exact fun nw a => nw (scc_pred_outside C S hm minimal mutu maxi sv e a)
    · exact fun na sw => na (inSub w sw)
  have second : ∀ v, S v → v ≠ m → ∀ w, (C.edge w v ∧ ¬ S w) ↔ (w, v) ∈ K.ent m := by
    intro v sv ne w
    rw [recs w v]
    constructor
    · rintro ⟨e, nw⟩
      exact ⟨ne, ((charS v).mp sv).resolve_left ne, e, (outer v sv ne w e).mp nw⟩
    · rintro ⟨_, _, e, na⟩
      exact ⟨e, (outer v sv ne w e).mpr na⟩
  refine ⟨fun v => ⟨?_, ?_⟩, second⟩
  · rintro ⟨sv, w, aug, out⟩
    by_cases ne : v = m
    · exact Or.inl ne
    · right
      rcases aug with ⟨s, t, hs, ht, e⟩ | ⟨hw, y, hy, hp⟩
      · have ht' : t = v := Option.some.inj ht.symm
        subst ht'
        have hs' : w = some s := hs
        exact ⟨s, (second t sv ne s).mp ⟨e, out s hs'⟩⟩
      · exfalso
        have hy' : y = v := Option.some.inj hy.symm
        subst hy'
        obtain ⟨_, lb⟩ := ((charS y).mp sv).resolve_left ne
        have anc := inSub y sv
        cases anc with
        | refl => exact ne rfl
        | tail _ e => have e2 : C.jungle.parent y = _ := e; rw [hp] at e2; cases e2
  · rintro (e | ⟨w, hw⟩)
    · rw [e]
      refine ⟨hm, ?_⟩
      cases hp : C.jungle.parent m with
      | none => exact ⟨none, Or.inr ⟨rfl, m, rfl, hp⟩, fun s h => by cases h⟩
      | some p =>
        refine ⟨some p, Or.inl ⟨p, m, rfl, rfl, C.real_tree_edges p m hp⟩, fun s h sp => ?_⟩
        have hs : s = p := (Option.some.inj h).symm
        subst hs
        have lt := C.jungle.parent_strict m
        rw [hp] at lt
        have := minimal s sp
        omega
    · have ne : v ≠ m := ((recs w v).mp hw).1
      have sv : S v := (charS v).mpr (Or.inr ((recs w v).mp hw).2.1)
      obtain ⟨e, nw⟩ := (second v sv ne w).mpr hw
      refine ⟨sv, some w, Or.inl ⟨w, v, rfl, rfl, e⟩, fun s h => ?_⟩
      have hs : w = s := Option.some.inj h
      rw [← hs]; exact nw

end LNF.Irreducible
