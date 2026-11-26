module

public import LNF.Irreducible.CollapseFallback

public section

/-! L09 (paper claims `irred:inline:finite_graph`, `irred:inline:reducible_delegation`,
`irred:def:collapse`): the tie between an irreducible configuration over a finite vertex list and the
reducible development is *constructed*, not assumed.

`NConf Nat` carries an `NJungle` whose virtual root interval need not contain the real intervals (the
repair of the vacuity of `Jungle Nat`, `jungle_nat_empty`).  Over the finite carrier `TieV verts`
the reducible `Jungle` exists: keep every interval, re-number only the root's right end beyond every
real one.  `tieInput` is the reducible `CollapseInputs` of the configuration; `tie_flowRep` shows that
the irreducible collapse flow `Flow.ofConfiguration C verts` is exactly its flow (`FlowRep`), so the
hypothesis of the delegation, fallback and collapse-bridge theorems is satisfiable for every
configuration whose edges and parents stay inside `verts`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal

section
variable (C : NConf Nat) (verts : List Nat)

/-- the finite carrier -/
abbrev TieV := {v : Nat // v ∈ verts}

theorem foldr_max_le (f : Nat → Nat) (l : List Nat) (v : Nat) (h : v ∈ l) :
    f v ≤ l.foldr (fun v a => max (f v) a) 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- a number beyond the root's right end and every real right end -/
@[expose] def tieM : Nat :=
  max (C.jungle.post none) (verts.foldr (fun v a => max (C.jungle.post (some v)) a) 0) + 1

theorem tieM_gt (v : Nat) (hv : v ∈ verts) : C.jungle.post (some v) < tieM C verts := by
  unfold tieM
  have h1 := foldr_max_le (fun v => C.jungle.post (some v)) verts v hv
  have h2 := Nat.le_max_right (C.jungle.post none)
    (verts.foldr (fun v a => max (C.jungle.post (some v)) a) 0)
  omega

theorem tieM_gt_root : C.jungle.post none < tieM C verts := by
  unfold tieM
  have := Nat.le_max_left (C.jungle.post none)
    (verts.foldr (fun v a => max (C.jungle.post (some v)) a) 0)
  omega

/-- the parent map on the carrier (total on a configuration whose parents stay inside `verts`) -/
@[expose] def tieParent (v : TieV verts) : Option (TieV verts) :=
  (C.jungle.parent v.1).bind (fun p => if h : p ∈ verts then some ⟨p, h⟩ else none)

theorem tieParent_val (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (v : TieV verts) : (tieParent C verts v).map Subtype.val = C.jungle.parent v.1 := by
  unfold tieParent
  cases hp : C.jungle.parent v.1 with
  | none => rfl
  | some p =>
    have hm := parentIn v.1 p v.2 hp
    simp [hm]

theorem tie_root_lt (v : Nat) : C.jungle.pre none < C.jungle.pre (some v) :=
  Nat.lt_trans (C.jungle.interval_valid none) (C.jungle.root_left v)

theorem tie_spans (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (v : TieV verts) : Reach (parentEdge (tieParent C verts)) none (some v) := by
  suffices key : ∀ k, ∀ w : TieV verts, C.jungle.pre (some w.1) = k →
      Reach (parentEdge (tieParent C verts)) none (some w) from key _ v rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w hk
    cases hp : tieParent C verts w with
    | none => exact Reach.tail Reach.refl ⟨w, rfl, hp⟩
    | some p =>
      have hv := tieParent_val C verts parentIn w
      rw [hp] at hv
      have hv' : C.jungle.parent w.1 = some p.1 := hv.symm
      have lt := C.jungle.parent_strict w.1
      rw [hv'] at lt
      exact Reach.tail (ih _ (by omega) p rfl) ⟨w, rfl, hp⟩

theorem reach_target {V : Type} {par : V → Option V} {a b : Option V}
    (h : Reach (parentEdge par) a b) : b = a ∨ ∃ v, b = some v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ e _ =>
    obtain ⟨v, hv, _⟩ := e
    exact Or.inr ⟨v, hv⟩

/-- the reducible jungle of a configuration over a finite carrier -/
@[expose] def tieJungle (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) :
    LNF.Jungle (TieV verts) where
  parent := tieParent C verts
  pre := fun o => C.jungle.pre (o.map Subtype.val)
  post := fun o => match o with
    | none => tieM C verts
    | some v => C.jungle.post (some v.1)
  interval_valid := by
    intro o
    cases o with
    | none =>
      have := tieM_gt_root C verts
      have := C.jungle.interval_valid none
      show C.jungle.pre none < tieM C verts
      omega
    | some v => exact C.jungle.interval_valid (some v.1)
  pre_injective := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some w =>
        have := tie_root_lt C w.1
        have h' : C.jungle.pre none = C.jungle.pre (some w.1) := h
        omega
    | some v =>
      cases b with
      | none =>
        have := tie_root_lt C v.1
        have h' : C.jungle.pre (some v.1) = C.jungle.pre none := h
        omega
      | some w =>
        have h' : C.jungle.pre (some v.1) = C.jungle.pre (some w.1) := h
        have := C.jungle.pre_injective _ _ h'
        have := Option.some.inj this
        exact congrArg some (Subtype.ext this)
  post_injective := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some w =>
        have := tieM_gt C verts w.1 w.2
        have h' : tieM C verts = C.jungle.post (some w.1) := h
        omega
    | some v =>
      cases b with
      | none =>
        have := tieM_gt C verts v.1 v.2
        have h' : C.jungle.post (some v.1) = tieM C verts := h
        omega
      | some w =>
        have h' : C.jungle.post (some v.1) = C.jungle.post (some w.1) := h
        have := C.jungle.post_injective _ _ h'
        have := Option.some.inj this
        exact congrArg some (Subtype.ext this)
  interval_laminar := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some w =>
        have h1 := tie_root_lt C w.1
        have h2 := tieM_gt C verts w.1 w.2
        exact Or.inl ⟨Nat.le_of_lt h1, Nat.le_of_lt h2⟩
    | some v =>
      cases b with
      | none =>
        have h1 := tie_root_lt C v.1
        have h2 := tieM_gt C verts v.1 v.2
        exact Or.inr (Or.inl ⟨Nat.le_of_lt h1, Nat.le_of_lt h2⟩)
      | some w => exact C.jungle.interval_laminar (some v.1) (some w.1)
  events_distinct := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        have := tieM_gt_root C verts
        have := C.jungle.interval_valid none
        show C.jungle.pre none ≠ tieM C verts
        omega
      | some w =>
        have h1 := C.jungle.root_left w.1
        have h2 := C.jungle.interval_valid none
        have h3 := C.jungle.interval_valid (some w.1)
        show C.jungle.pre none ≠ C.jungle.post (some w.1)
        omega
    | some v =>
      cases b with
      | none =>
        have h1 := tieM_gt C verts v.1 v.2
        have h3 := C.jungle.interval_valid (some v.1)
        show C.jungle.pre (some v.1) ≠ tieM C verts
        omega
      | some w => exact C.jungle.events_distinct (some v.1) (some w.1)
  parent_strict := by
    intro v
    have hv := tieParent_val C verts parentIn v
    have lt := C.jungle.parent_strict v.1
    rw [← hv] at lt
    exact lt
  spans := tie_spans C verts parentIn
  ancestry_intervals := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        exact ⟨fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun _ => Reach.refl⟩
      | some w =>
        have h1 := tie_root_lt C w.1
        have h2 := tieM_gt C verts w.1 w.2
        exact ⟨fun _ => ⟨Nat.le_of_lt h1, Nat.le_of_lt h2⟩,
          fun _ => tie_spans C verts parentIn w⟩
    | some v =>
      cases b with
      | none =>
        have h1 := tie_root_lt C v.1
        constructor
        · intro r
          rcases reach_target r with e | ⟨z, hz⟩
          · cases e
          · cases hz
        · intro ⟨hp, _⟩
          have hp' : C.jungle.pre (some v.1) ≤ C.jungle.pre none := hp
          omega
      | some w =>
        refine Iff.trans ?_ (C.jungle.ancestry_real v.1 w.1)
        constructor
        · intro r
          -- map the chain onto the naturals
          have key : ∀ (b : Option (TieV verts)), Reach (parentEdge (tieParent C verts)) (some v) b →
              Reach (parentEdge C.jungle.parent) (some v.1) (b.map Subtype.val) := by
            intro b r
            induction r with
            | refl => exact Reach.refl
            | tail _ e ih =>
              obtain ⟨z, hz, hp⟩ := e
              subst hz
              refine Reach.tail ih ⟨z.1, rfl, ?_⟩
              have := tieParent_val C verts parentIn z
              rw [hp] at this
              exact this.symm
          exact key (some w) r
        · intro r
          have key : ∀ (b : Option Nat), Reach (parentEdge C.jungle.parent) (some v.1) b →
              ∀ y, b = some y → ∀ hy : y ∈ verts,
                Reach (parentEdge (tieParent C verts)) (some v) (some ⟨y, hy⟩) := by
            intro b r
            induction r with
            | refl =>
              intro y hb hy
              have := Option.some.inj hb
              subst this
              exact Reach.refl
            | @tail m z r' e ih =>
              intro y hb hy
              obtain ⟨z', hz, hp⟩ := e
              rw [hz] at hb
              have hz' := Option.some.inj hb
              subst hz'
              cases m with
              | none =>
                rcases reach_target r' with e2 | ⟨q, hq⟩
                · cases e2
                · cases hq
              | some p =>
                have hm := parentIn z' p hy hp
                refine Reach.tail (ih p rfl hm) ⟨⟨z', hy⟩, rfl, ?_⟩
                unfold tieParent
                simp [hp, hm]
          exact key (some w.1) r w.1 rfl w.2

open Classical in
/-- the reducible collapse input of a configuration over `verts` -/
@[expose] noncomputable def tieInput (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) :
    LNF.Reducible.CollapseInputs (TieV verts) where
  vertices := verts.attach
  edge := fun a b => decide (C.edge a.1 b.1)
  jungle := tieJungle C verts parentIn


theorem tie_reach_iff (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (x y : TieV verts) :
    Reach (parentEdge (tieParent C verts)) (some x) (some y) ↔
      Reach (parentEdge C.jungle.parent) (some x.1) (some y.1) :=
  ((tieJungle C verts parentIn).ancestry_intervals (some x) (some y)).trans
    (C.jungle.ancestry_real x.1 y.1).symm

/-- **The tie is a `FlowRep`:** the irreducible collapse flow of the configuration is exactly the
flow of the reducible input `tieInput`, read through the carrier injection. -/
theorem tie_flowRep (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) :
    FlowRep (tieInput C verts parentIn) Subtype.val (Flow.ofConfiguration C verts) where
  inj := fun _ _ h => Subtype.ext h
  verts := by simp [tieInput, Flow.ofConfiguration]
  edge := fun _ _ => rfl
  pre := fun _ => rfl
  post := fun _ => rfl

theorem tie_registered (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (v : TieV verts) : v ∈ (tieInput C verts parentIn).vertices :=
  List.mem_attach verts v

theorem tie_nodup (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (hnd : verts.Nodup) : (tieInput C verts parentIn).vertices.Nodup := by
  show verts.attach.Nodup
  have h : (verts.attach.map Subtype.val).Nodup := by simpa using hnd
  exact List.Pairwise.of_map Subtype.val (fun a b hab => fun e => hab (congrArg Subtype.val e)) h

open Classical in
/-- **The tied reducible input is a valid input** (a DFS jungle of its graph). -/
theorem tie_valid (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) :
    LNF.Reducible.ValidInput (tieInput C verts parentIn) where
  realTree := by
    intro a b h
    have hv := tieParent_val C verts parentIn b
    have h' : tieParent C verts b = some a := h
    rw [h'] at hv
    have hp : C.jungle.parent b.1 = some a.1 := hv.symm
    have := C.real_tree_edges a.1 b.1 hp
    show decide (C.edge a.1 b.1) = true
    exact decide_eq_true this
  dfs := by
    intro a b h
    rcases h with ⟨x, y, hx, hy, he⟩ | ⟨hn, y, hy, hp⟩
    · subst hx hy
      have he' : C.edge x.1 y.1 := of_decide_eq_true he
      rcases C.dfs_valid (some x.1) (some y.1) (Or.inl ⟨x.1, y.1, rfl, rfl, he'⟩) with r | r | r
      · exact Or.inl ((tie_reach_iff C verts parentIn x y).mpr r)
      · exact Or.inr (Or.inl ((tie_reach_iff C verts parentIn y x).mpr r))
      · exact Or.inr (Or.inr r)
    · subst hn hy
      exact Or.inl (tie_spans C verts parentIn y)

/-- two descending lists (by an injective key) that are permutations of each other are equal -/
theorem eq_of_desc_perm (f : Nat → Nat) : ∀ (l1 l2 : List Nat), l1.Perm l2 →
    l1.Pairwise (fun a b => f b < f a) → l2.Pairwise (fun a b => f b < f a) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 p _ _; exact (List.perm_nil.mp p.symm).symm
  | cons a t1 ih =>
    intro l2 p h1 h2
    cases l2 with
    | nil => exact absurd (List.perm_nil.mp p) (by simp)
    | cons b t2 =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      by_cases e : a = b
      · subst e
        have p' := (List.perm_cons _).mp p
        rw [ih t2 p' h1'.2 h2'.2]
      · have ha : a ∈ t2 := by
          have := p.mem_iff.mp (List.mem_cons_self (a := a) (l := t1))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h e
          · exact h
        have hb : b ∈ t1 := by
          have := p.symm.mem_iff.mp (List.mem_cons_self (a := b) (l := t2))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm e
          · exact h
        have x1 := h2'.1 a ha
        have x2 := h1'.1 b hb
        omega

/-- the configuration's descending vertex order is the reducible reverse preorder -/
theorem tie_order (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (hnd : verts.Nodup) (O : List Nat) (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    O = (LNF.Reducible.reversePreorder (tieInput C verts parentIn)).map Subtype.val := by
  let L := LNF.Reducible.reversePreorder (tieInput C verts parentIn)
  have Lperm : L.Perm verts.attach := List.mergeSort_perm _ _
  have Lnd : L.Nodup := Lperm.nodup_iff.mpr (tie_nodup C verts parentIn hnd)
  have Lmem : ∀ v : Nat, v ∈ L.map Subtype.val ↔ v ∈ verts := by
    intro v
    constructor
    · intro h
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact x.2
    · intro h
      exact List.mem_map.mpr ⟨⟨v, h⟩, Lperm.mem_iff.mpr (List.mem_attach verts _), rfl⟩
  have Lmnd : (L.map Subtype.val).Nodup :=
    List.Pairwise.map Subtype.val (fun a b hab => fun e => hab (Subtype.ext e)) Lnd
  have Ond : O.Nodup := sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have perm : O.Perm (L.map Subtype.val) :=
    (List.perm_ext_iff_of_nodup Ond Lmnd).mpr (fun v => (memO v).trans (Lmem v).symm)
  have ord : (L.map Subtype.val).Pairwise
      (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)) := by
    rw [List.pairwise_map]
    have o1 := LNF.Reducible.reversePreorder_order (tieInput C verts parentIn)
    have both := o1.and Lnd
    refine both.imp (fun {a b} hab => ?_)
    obtain ⟨hle, hne⟩ := hab
    have hle' : C.jungle.pre (some b.1) ≤ C.jungle.pre (some a.1) := hle
    have hne' : C.jungle.pre (some b.1) ≠ C.jungle.pre (some a.1) := by
      intro e
      have := C.jungle.pre_injective _ _ e
      have := Option.some.inj this
      exact hne (Subtype.ext this).symm
    omega
  exact eq_of_desc_perm (fun a => C.jungle.pre (some a)) O _ perm sort ord

/-- **The tie exists for every configuration over a nonempty finite vertex list.**  The reducible
input `I` is valid, registers exactly the vertices, is duplicate free, its flow is the irreducible
collapse flow of the configuration (`FlowRep`), and the driver's vertex order is its reverse
preorder: the hypotheses of the delegation and fallback theorems are satisfiable for every
configuration whose parents stay inside `verts`. -/
theorem tie_exists (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (hnd : verts.Nodup) (hne : verts ≠ []) (O : List Nat) (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    ∃ (I : LNF.Reducible.CollapseInputs (TieV verts)) (enc : TieV verts → Nat) (dec : Nat → TieV verts),
      (∀ v, dec (enc v) = v) ∧ FlowRep I enc (Flow.ofConfiguration C verts) ∧
      LNF.Reducible.ValidInput I ∧ (∀ v, v ∈ I.vertices) ∧ I.vertices.Nodup ∧
      O = (LNF.Reducible.reversePreorder I).map enc := by
  classical
  have hmem : verts.head hne ∈ verts := List.head_mem hne
  let d : TieV verts := ⟨verts.head hne, hmem⟩
  refine ⟨tieInput C verts parentIn, Subtype.val,
    fun n => if h : n ∈ verts then ⟨n, h⟩ else d, ?_, tie_flowRep C verts parentIn,
    tie_valid C verts parentIn, tie_registered C verts parentIn, tie_nodup C verts parentIn hnd,
    tie_order C verts parentIn hnd O memO sort⟩
  intro v
  simp [v.2]

end

end LNF.Irreducible
