module

public import GraphIso

public section

/-! Canonical one-vertex pointed augmentation (`irred:inline:pointed_augmentation`).

Section `sec:enum` generates the CFG classes on `k + 1` vertices as the canonical forms of the
one-vertex extensions of the pointed-digraph classes on `k` vertices, filtering the CFG reachability
condition only at the final level.  Here: a pointed digraph restricts to one on a vertex fewer by
deleting *any* non-distinguished vertex and is entry-isomorphic to a one-vertex extension of that
restriction (`restrict_any`); extensions transport along entry isomorphisms of the base
(`ext_transport`), so one representative per `k`-vertex class suffices (`augmentation_complete`);
with a complete invariant, which exists (`canon_exists`), the canonical forms of the extensions are
exactly the canonical forms of all `(k + 1)`-vertex pointed digraphs, before and after the CFG
filter (`augmentation_canonical`, `augmentation_canonical_cfg`).  Reachability is not closed under
deleting an arbitrary non-distinguished vertex (`cfg_not_deletion_closed`), the paper's reason for
filtering at the final level; it is closed under deleting a farthest vertex
(`cfg_deletion_closed`), so augmenting only the CFG classes would also be complete
(`augmentation_complete_cfg`). -/

set_option autoImplicit false

namespace LNF.Irreducible.Augment

open ReducibleFlow.Formal

variable {V W U : Type}

/-- A pointed digraph: any edge relation (self-loops and edges into the entry allowed) and a
distinguished entry. -/
structure PD (V : Type) where
  E : V → V → Prop
  root : V

/-- Entry-preserving isomorphism. -/
def PIso (G : PD V) (H : PD W) : Prop :=
  ∃ i : GraphIso G.E H.E, i.forward G.root = H.root

theorem piso_refl (G : PD V) : PIso G G := ⟨GraphIso.refl _, rfl⟩

theorem piso_symm {G : PD V} {H : PD W} : PIso G H → PIso H G
  | ⟨i, h⟩ => ⟨i.symm, by show i.backward H.root = G.root; rw [← h, i.left_inverse]⟩

theorem piso_trans {G : PD V} {H : PD W} {K : PD U} : PIso G H → PIso H K → PIso G K
  | ⟨i, h⟩, ⟨j, k⟩ => ⟨i.trans j, by show j.forward (i.forward G.root) = K.root; rw [h, k]⟩

/-- The CFG condition: every vertex is reachable from the entry. -/
def IsCFG (G : PD V) : Prop := ∀ v, Reach G.E G.root v

theorem piso_cfg {G : PD V} {H : PD W} (h : PIso G H) (c : IsCFG G) : IsCFG H := by
  obtain ⟨i, hr⟩ := h
  intro w
  have := (iso_reach_iff i (a := G.root) (b := i.backward w)).mp (c _)
  rwa [hr, i.right_inverse] at this

theorem piso_cfg_iff {G : PD V} {H : PD W} (h : PIso G H) : IsCFG G ↔ IsCFG H :=
  ⟨piso_cfg h, piso_cfg (piso_symm h)⟩

/-- Relabel a pointed digraph along a bijection. -/
def relabel (G : PD V) (f : V → W) (g : W → V) : PD W :=
  ⟨fun a b => G.E (g a) (g b), f G.root⟩

theorem piso_relabel (G : PD V) (f : V → W) (g : W → V) (gf : ∀ a, g (f a) = a)
    (fg : ∀ b, f (g b) = b) : PIso G (relabel G f g) :=
  ⟨⟨f, g, gf, fg, fun a b => by show G.E a b ↔ G.E (g (f a)) (g (f b)); rw [gf, gf]⟩, rfl⟩

/-- `H` is a one-vertex extension of `G`: it lives on `Option V` (the new vertex is `none`), keeps
the entry and restricts to `G` on the old vertices; the new vertex's in-, out- and self-edges are
arbitrary. -/
def IsExt (G : PD V) (H : PD (Option V)) : Prop :=
  H.root = some G.root ∧ ∀ a b, H.E (some a) (some b) ↔ G.E a b

/-- Delete a non-distinguished vertex. -/
def delete [DecidableEq V] (G : PD V) (v : V) (hv : v ≠ G.root) : PD {w // w ≠ v} :=
  ⟨fun a b => G.E a.1 b.1, ⟨G.root, fun h => hv h.symm⟩⟩

def toOpt [DecidableEq V] (v w : V) : Option {w // w ≠ v} :=
  if h : w = v then none else some ⟨w, h⟩

def ofOpt (v : V) : Option {w // w ≠ v} → V
  | none => v
  | some w => w.1

theorem ofOpt_toOpt [DecidableEq V] (v w : V) : ofOpt v (toOpt v w) = w := by
  unfold toOpt
  split
  · rename_i h; exact h.symm
  · rfl

theorem toOpt_ofOpt [DecidableEq V] (v : V) (o : Option {w // w ≠ v}) : toOpt v (ofOpt v o) = o := by
  cases o with
  | none => simp [toOpt, ofOpt]
  | some w => simp [toOpt, ofOpt, w.2]

/-- **Restriction by any non-distinguished vertex**: deleting `v ≠ root` gives a pointed digraph
on a vertex fewer, and `G` is entry-isomorphic to a one-vertex extension of it (the new vertex
playing `v`). -/
theorem restrict_any [DecidableEq V] (G : PD V) (v : V) (hv : v ≠ G.root) :
    IsExt (delete G v hv) (relabel G (toOpt v) (ofOpt v)) ∧
      PIso G (relabel G (toOpt v) (ofOpt v)) := by
  refine ⟨⟨?_, fun a b => Iff.rfl⟩, piso_relabel G _ _ (ofOpt_toOpt v) (toOpt_ofOpt v)⟩
  have : G.root ≠ v := fun h => hv h.symm
  simp [relabel, delete, toOpt, this]

theorem opt_map_inv {f : V → W} {g : W → V} (h : ∀ v, g (f v) = v) (o : Option V) :
    (o.map f).map g = o := by
  cases o <;> simp [h]

/-- **Extensions transport along entry isomorphisms of the base**, so the generator may extend one
representative per class. -/
theorem ext_transport {G : PD V} {G' : PD W} (h : PIso G G') {H : PD (Option V)} (hH : IsExt G H) :
    ∃ H' : PD (Option W), IsExt G' H' ∧ PIso H H' := by
  obtain ⟨i, hr⟩ := h
  refine ⟨relabel H (Option.map i.forward) (Option.map i.backward), ⟨?_, ?_⟩,
    piso_relabel H _ _ (opt_map_inv i.left_inverse) (opt_map_inv i.right_inverse)⟩
  · show H.root.map i.forward = some G'.root
    rw [hH.1, ← hr]; rfl
  · intro a b
    show H.E (some (i.backward a)) (some (i.backward b)) ↔ G'.E a b
    rw [hH.2, i.edge_iff, i.right_inverse, i.right_inverse]

/-- Close the gap at `v`: `Fin (k + 1)` minus `v` is in bijection with `Fin k`. -/
def squeeze {k : Nat} (v : Fin (k + 1)) (w : {w : Fin (k + 1) // w ≠ v}) : Fin k :=
  if h : w.1.val < v.val then ⟨w.1.val, by have := v.isLt; omega⟩
  else ⟨w.1.val - 1, by
    have := w.1.isLt
    have : w.1.val ≠ v.val := fun e => w.2 (Fin.ext e)
    omega⟩

def unsqueeze {k : Nat} (v : Fin (k + 1)) (i : Fin k) : {w : Fin (k + 1) // w ≠ v} :=
  if h : i.val < v.val then
    ⟨⟨i.val, by have := i.isLt; omega⟩,
      fun e => absurd (congrArg Fin.val e) (show i.val ≠ v.val by omega)⟩
  else
    ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
      fun e => absurd (congrArg Fin.val e) (show i.val + 1 ≠ v.val by omega)⟩

theorem squeeze_unsqueeze {k : Nat} (v : Fin (k + 1)) (i : Fin k) :
    squeeze v (unsqueeze v i) = i := by
  apply Fin.ext
  by_cases h : i.val < v.val
  · simp [squeeze, unsqueeze, h]
  · have h' : ¬ i.val + 1 < v.val := by omega
    simp [squeeze, unsqueeze, h, h']

theorem unsqueeze_squeeze {k : Nat} (v : Fin (k + 1)) (w : {w : Fin (k + 1) // w ≠ v}) :
    unsqueeze v (squeeze v w) = w := by
  apply Subtype.ext
  apply Fin.ext
  have hne : w.1.val ≠ v.val := fun e => w.2 (Fin.ext e)
  by_cases h : w.1.val < v.val
  · simp [squeeze, unsqueeze, h]
  · have h' : ¬ w.1.val - 1 < v.val := by omega
    simp [squeeze, unsqueeze, h, h']
    omega

/-- `Option (Fin k)` (the extension's vertex type) is in bijection with `Fin (k + 1)`. -/
def optFin {k : Nat} : Option (Fin k) → Fin (k + 1)
  | none => Fin.last k
  | some i => i.castSucc

def finOpt {k : Nat} (j : Fin (k + 1)) : Option (Fin k) :=
  if h : j.val < k then some ⟨j.val, h⟩ else none

theorem finOpt_optFin {k : Nat} (o : Option (Fin k)) : finOpt (optFin o) = o := by
  cases o with
  | none => simp [optFin, finOpt]
  | some i => simp [optFin, finOpt, i.isLt]

theorem optFin_finOpt {k : Nat} (j : Fin (k + 1)) : optFin (finOpt j) = j := by
  apply Fin.ext
  by_cases h : j.val < k
  · simp [optFin, finOpt, h]
  · have := j.isLt
    simp [optFin, finOpt, h]
    omega

/-- **Completeness of one-vertex augmentation** (`irred:inline:pointed_augmentation`): if `Rep`
holds a representative of every entry-isomorphism class of pointed digraphs on `k ≥ 1` vertices,
every pointed digraph on `k + 1` vertices is entry-isomorphic to a one-vertex extension of a
representative. -/
theorem augmentation_complete {k : Nat} (hk : 1 ≤ k) (Rep : PD (Fin k) → Prop)
    (hRep : ∀ G : PD (Fin k), ∃ R, Rep R ∧ PIso G R) (H : PD (Fin (k + 1))) :
    ∃ R, Rep R ∧ ∃ X : PD (Option (Fin k)), IsExt R X ∧ PIso H X := by
  -- a non-distinguished vertex exists since `k + 1 ≥ 2`
  obtain ⟨v, hv⟩ : ∃ v : Fin (k + 1), v ≠ H.root := by
    by_cases h0 : H.root.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e).symm⟩
  obtain ⟨hext, hiso⟩ := restrict_any H v hv
  -- the deletion, relabelled onto `Fin k`
  have hD := piso_relabel (delete H v hv) (squeeze v) (unsqueeze v)
    (unsqueeze_squeeze v) (squeeze_unsqueeze v)
  obtain ⟨R, hR, hDR⟩ := hRep (relabel (delete H v hv) (squeeze v) (unsqueeze v))
  obtain ⟨X, hX, hXiso⟩ := ext_transport (piso_trans hD hDR) hext
  exact ⟨R, hR, X, hX, piso_trans hiso hXiso⟩

/-- Every one-vertex extension is a pointed digraph on `k + 1` vertices. -/
theorem ext_on_succ {k : Nat} (X : PD (Option (Fin k))) :
    PIso X (relabel X optFin finOpt) :=
  piso_relabel X _ _ finOpt_optFin optFin_finOpt

/-- A complete invariant of entry isomorphism exists (the isomorphism class itself). -/
theorem canon_exists (V : Type) :
    ∃ (C : Type) (canon : PD V → C), ∀ X Y, canon X = canon Y ↔ PIso X Y := by
  let s : Setoid (PD V) := ⟨PIso, ⟨piso_refl, piso_symm, piso_trans⟩⟩
  exact ⟨Quotient s, Quotient.mk s, fun X Y =>
    ⟨fun h => @Quotient.exact _ s X Y h, fun h => @Quotient.sound _ s X Y h⟩⟩

/-- **Canonical augmentation, exactly**: for a complete invariant `canon` (equal exactly on
entry-isomorphic inputs, so each class gets one value), the canonical forms of the one-vertex
extensions of the representatives are exactly the canonical forms of all `(k + 1)`-vertex pointed
digraphs. -/
theorem augmentation_canonical {k : Nat} (hk : 1 ≤ k) (Rep : PD (Fin k) → Prop)
    (hRep : ∀ G : PD (Fin k), ∃ R, Rep R ∧ PIso G R) {C : Type}
    (canon : PD (Option (Fin k)) → C) (hcanon : ∀ X Y, canon X = canon Y ↔ PIso X Y) (c : C) :
    (∃ R, Rep R ∧ ∃ X, IsExt R X ∧ canon X = c) ↔ ∃ X : PD (Option (Fin k)), canon X = c := by
  constructor
  · rintro ⟨_, _, X, _, hc⟩
    exact ⟨X, hc⟩
  · rintro ⟨X, hc⟩
    obtain ⟨R, hR, Y, hY, hiso⟩ := augmentation_complete hk Rep hRep (relabel X optFin finOpt)
    refine ⟨R, hR, Y, hY, ?_⟩
    rw [← hc]
    exact (hcanon Y X).mpr (piso_symm (piso_trans (ext_on_succ X) hiso))

/-- **The CFG filter applied only at the final level** gives exactly the CFG classes: reachability
from the entry is invariant under entry isomorphism. -/
theorem augmentation_canonical_cfg {k : Nat} (hk : 1 ≤ k) (Rep : PD (Fin k) → Prop)
    (hRep : ∀ G : PD (Fin k), ∃ R, Rep R ∧ PIso G R) {C : Type}
    (canon : PD (Option (Fin k)) → C) (hcanon : ∀ X Y, canon X = canon Y ↔ PIso X Y) (c : C) :
    (∃ R, Rep R ∧ ∃ X, IsExt R X ∧ IsCFG X ∧ canon X = c) ↔
      ∃ X : PD (Option (Fin k)), IsCFG X ∧ canon X = c := by
  constructor
  · rintro ⟨_, _, X, _, hX, hc⟩
    exact ⟨X, hX, hc⟩
  · rintro ⟨X, hX, hc⟩
    obtain ⟨R, hR, Y, hY, hiso⟩ := augmentation_complete hk Rep hRep (relabel X optFin finOpt)
    have hXY : PIso X Y := piso_trans (ext_on_succ X) hiso
    refine ⟨R, hR, Y, hY, piso_cfg hXY hX, ?_⟩
    rw [← hc]
    exact (hcanon Y X).mpr (piso_symm hXY)

/-- The path `0 → 1 → 2` entered at `0`. -/
def path3 : PD (Fin 3) :=
  ⟨fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2), 0⟩

/-- **Reachability is not closed under vertex deletion**: the path is a CFG, but deleting its middle
vertex leaves the last one unreachable -- hence the filter is applied at the final level. -/
theorem cfg_not_deletion_closed :
    IsCFG path3 ∧ ∃ h : (1 : Fin 3) ≠ path3.root, ¬ IsCFG (delete path3 1 h) := by
  refine ⟨?_, by decide, ?_⟩
  · intro w
    have e01 : path3.E 0 1 := Or.inl ⟨rfl, rfl⟩
    have e12 : path3.E 1 2 := Or.inr ⟨rfl, rfl⟩
    match w with
    | ⟨0, _⟩ => exact .refl
    | ⟨1, _⟩ => exact .tail .refl e01
    | ⟨2, _⟩ => exact .tail (.tail .refl e01) e12
  · intro hc
    have key : ∀ w, Reach (delete path3 1 (by decide)).E (delete path3 1 (by decide)).root w →
        w.1.val = 0 := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail b c _ e ih =>
        have hc1 : c.1.val ≠ 1 := fun h => c.2 (Fin.ext h)
        rcases e with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hc1
        · omega
    have := key ⟨2, by decide⟩ (hc _)
    simp at this

/-! Reachability *is* closed under deleting a suitable vertex: one at maximal distance from the
entry.  So filtering at every level would also be complete; the final-level filter is a choice,
not forced by `cfg_not_deletion_closed`. -/

/-- Reachable from the entry within `l` steps. -/
def RL (G : PD V) : Nat → V → Prop
  | 0, w => w = G.root
  | l + 1, w => RL G l w ∨ ∃ u, RL G l u ∧ G.E u w

theorem rl_root (G : PD V) : ∀ l, RL G l G.root
  | 0 => rfl
  | l + 1 => Or.inl (rl_root G l)

theorem rl_mono (G : PD V) {l : Nat} {w : V} (h : RL G l w) : ∀ m, RL G (l + m) w
  | 0 => h
  | m + 1 => Or.inl (rl_mono G h m)

theorem rl_le {G : PD V} {l l' : Nat} {w : V} (h : RL G l w) (hl : l ≤ l') : RL G l' w := by
  have := rl_mono G h (l' - l)
  rwa [Nat.add_sub_of_le hl] at this

theorem reach_rl {G : PD V} {w : V} (h : Reach G.E G.root w) : ∃ l, RL G l w := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ e ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l + 1, Or.inr ⟨_, hl, e⟩⟩

theorem cfg_uniform {k : Nat} (G : PD (Fin k)) (hG : IsCFG G) : ∃ l, ∀ w, RL G l w := by
  have : ∀ m, ∃ l, ∀ w : Fin k, w.val < m → RL G l w := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨l, hl⟩ := ih
      by_cases hm : m < k
      · obtain ⟨l', hl'⟩ := reach_rl (hG ⟨m, hm⟩)
        refine ⟨l + l', fun w hw => ?_⟩
        by_cases hwm : w.val < m
        · exact rl_mono G (hl w hwm) l'
        · have : w = ⟨m, hm⟩ := Fin.ext (show w.val = m by omega)
          subst this
          rw [Nat.add_comm]
          exact rl_mono G hl' l
      · exact ⟨l, fun w hw => hl w (by have := w.isLt; omega)⟩
  obtain ⟨l, hl⟩ := this k
  exact ⟨l, fun w => hl w w.isLt⟩

/-- A vertex outside the `l`-step layer is avoided by every walk of length `≤ l + 1` to another
vertex. -/
theorem deletion_of_layer [DecidableEq V] {G : PD V} {l : Nat} {v : V} (hv : v ≠ G.root)
    (hnot : ¬ RL G l v) :
    ∀ j, j ≤ l + 1 → ∀ w (hw : w ≠ v), RL G j w →
      Reach (delete G v hv).E (delete G v hv).root ⟨w, hw⟩ := by
  intro j
  induction j with
  | zero =>
    intro _ w hw h
    subst h
    exact .refl
  | succ j ih =>
    intro hj w hw h
    rcases h with h | ⟨u, hu, e⟩
    · exact ih (by omega) w hw h
    · have huv : u ≠ v := fun e' => hnot (by subst e'; exact rl_le hu (by omega))
      exact .tail (ih (by omega) u huv hu) e

theorem cfg_layer_split [DecidableEq V] (G : PD V) :
    ∀ l, (∀ w, RL G l w) → (∀ w, w = G.root) ∨ ∃ v, ∃ hv : v ≠ G.root, IsCFG (delete G v hv) := by
  intro l
  induction l with
  | zero => exact fun h => Or.inl h
  | succ l ih =>
    intro h
    by_cases hall : ∀ w, RL G l w
    · exact ih hall
    · obtain ⟨v, hv⟩ := Classical.not_forall.mp hall
      have hvr : v ≠ G.root := fun e => hv (by rw [e]; exact rl_root G l)
      exact Or.inr ⟨v, hvr, fun w =>
        deletion_of_layer hvr hv (l + 1) (Nat.le_refl _) w.1 w.2 (h w.1)⟩

/-- **CFGs are closed under deleting a farthest vertex**: every CFG on `k + 1 ≥ 2` vertices has a
non-entry vertex whose deletion leaves a CFG. -/
theorem cfg_deletion_closed {k : Nat} (hk : 1 ≤ k) (G : PD (Fin (k + 1))) (hG : IsCFG G) :
    ∃ v, ∃ hv : v ≠ G.root, IsCFG (delete G v hv) := by
  obtain ⟨l, hl⟩ := cfg_uniform G hG
  rcases cfg_layer_split G l hl with h | h
  · exfalso
    by_cases h0 : G.root.val = 0
    · have h1 : 1 = G.root.val := congrArg Fin.val (h ⟨1, by omega⟩)
      omega
    · exact h0 (congrArg Fin.val (h ⟨0, by omega⟩)).symm
  · exact h

/-- **Augmentation over the CFG classes alone is also complete for the CFG classes**: one
representative per CFG class on `k` vertices suffices. -/
theorem augmentation_complete_cfg {k : Nat} (hk : 1 ≤ k) (Rep : PD (Fin k) → Prop)
    (hRep : ∀ G : PD (Fin k), IsCFG G → ∃ R, Rep R ∧ PIso G R) (H : PD (Fin (k + 1)))
    (hH : IsCFG H) :
    ∃ R, Rep R ∧ ∃ X : PD (Option (Fin k)), IsExt R X ∧ PIso H X := by
  obtain ⟨v, hv, hcfg⟩ := cfg_deletion_closed hk H hH
  obtain ⟨hext, hiso⟩ := restrict_any H v hv
  have hD := piso_relabel (delete H v hv) (squeeze v) (unsqueeze v)
    (unsqueeze_squeeze v) (squeeze_unsqueeze v)
  obtain ⟨R, hR, hDR⟩ := hRep _ (piso_cfg hD hcfg)
  obtain ⟨X, hX, hXiso⟩ := ext_transport (piso_trans hD hDR) hext
  exact ⟨R, hR, X, hX, piso_trans hiso hXiso⟩

end LNF.Irreducible.Augment
