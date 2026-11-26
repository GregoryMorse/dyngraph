module

public import Dom.Delete.Kids
public import Dom.Dataflow.Worklist
public import Dom.Dataflow.Equations

/-! The decremental recomputation as a monotone system (round D07, part 3).

After deleting `(x, y)` (with `z = idom y` and `y` still reachable) the dominators of the *affected* children
of `z` are the unknowns.  A value is `none` (not yet resolved: the top element, skipped by the
intersections, the `None` of `dominators.py`) or `some s` (a dominator set).  The equation of an affected
`w` is the dataflow equation

  `w ↦ {w} ∪ ⋂ { Ext q | q a reachable predecessor of w whose term is resolved }`,

where the term `Ext q` of a predecessor `q` is its (old) dominator set if `q` lies below no affected child, and
`Dint c q ∪ val c` if `q` lies below the affected child `c` (`Dint c q` are the old dominators of `q` that are
dominated by `c`): exactly `domSt[q] ∪ domDy[pseudoAffected[q]]`.  `Fo` is monotone and self-stable, so the
generic worklist theory of `Dom.Dataflow.Worklist` applies with any sound re-add policy. -/

namespace Dom

namespace Dec

public section

/-- The value lattice: `none` is the unresolved top; `some s` a set. -/
@[expose] def Le {n : Nat} : Option (Fin n → Prop) → Option (Fin n → Prop) → Prop
  | _, none => True
  | some s, some t => ∀ d, s d → t d
  | none, some _ => False

variable {n : Nat}

theorem Le.refl (a : Option (Fin n → Prop)) : Le a a := by
  cases a <;> simp [Le]

theorem Le.trans {a b c : Option (Fin n → Prop)} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  cases a <;> cases b <;> cases c <;> simp only [Le] at h1 h2 ⊢ <;>
    first | trivial | exact h1.elim | exact h2.elim | exact fun d hd => h2 d (h1 d hd)

theorem Le.none_right (a : Option (Fin n → Prop)) : Le a none := by
  cases a <;> trivial

theorem Le.none_left {b : Option (Fin n → Prop)} (h : Le none b) : b = none := by
  cases b with
  | none => rfl
  | some t => exact h.elim

theorem Le.some_right {a : Option (Fin n → Prop)} {t : Fin n → Prop} (h : Le a (some t)) :
    ∃ s, a = some s ∧ ∀ d, s d → t d := by
  cases a with
  | none => exact h.elim
  | some s => exact ⟨s, rfl, h⟩

/-- The deletion context: the graph, the root, the deleted edge `(x, y)`, `z = idom y`, the predicate of
affected children of `z`, and the child above each vertex. -/
structure Ctx (n : Nat) where
  G : Graph n
  G' : Graph n
  r : Fin n
  z : Fin n
  Aff : Fin n → Prop
  top : Fin n → Option (Fin n)
  hsub : ∀ a b, G' a b → G a b
  hz : Reach G r z
  hreach : ∀ q, Reach G r q → Reach G' r q
  hstatic : ∀ q d, Reach G r q → (∀ c, Aff c → IDom G r z c → ¬ Dom G r c q) →
    (Dom G' r d q ↔ Dom G r d q)
  hblock : ∀ c p d, IDom G r z c → Dom G r c p → Reach G' r p →
    (Dom G' r d p ↔ Dom G' r d c ∨ (Dom G r c d ∧ Dom G r d p))
  hAff : ∀ c, Aff c → IDom G r z c
  top_spec : ∀ q c, top q = some c ↔ Aff c ∧ Dom G r c q

namespace Ctx

variable (C : Ctx n)

/-- `q` is a reachable predecessor of `w` after the deletion. -/
@[expose] def Pred (w q : Fin n) : Prop := C.G' q w ∧ Reach C.G' C.r q

/-- The term of `q` is resolved: `q` lies below no affected child, or below a resolved one. -/
@[expose] def Res (val : Fin n → Option (Fin n → Prop)) (q : Fin n) : Prop :=
  match C.top q with
  | none => True
  | some c => val c ≠ none

/-- The term of `q`: its old dominators, or the old internal ones joined with the value of its child. -/
@[expose] def Ext (val : Fin n → Option (Fin n → Prop)) (q d : Fin n) : Prop :=
  match C.top q with
  | none => Dom C.G C.r d q
  | some c => (Dom C.G C.r c d ∧ Dom C.G C.r d q) ∨ ∃ s, val c = some s ∧ s d

open Classical in
/-- **The equation operator.** -/
@[expose] noncomputable def Fo (val : Fin n → Option (Fin n → Prop)) (w : Fin n) : Option (Fin n → Prop) :=
  if ∃ q, C.Pred w q ∧ C.Res val q then
    some (fun d => d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d)
  else none

variable {C}

theorem res_mono {a b : Fin n → Option (Fin n → Prop)} (h : ∀ c, C.Aff c → Le (a c) (b c)) {q : Fin n}
    (hb : C.Res b q) : C.Res a q := by
  unfold Ctx.Res at hb ⊢
  cases hq : C.top q with
  | none => trivial
  | some c =>
    rw [hq] at hb
    have hc : C.Aff c := ((C.top_spec q c).mp hq).1
    intro ha
    have := h c hc
    rw [ha] at this
    exact hb (Le.none_left this)

theorem ext_mono {a b : Fin n → Option (Fin n → Prop)} (h : ∀ c, C.Aff c → Le (a c) (b c)) {q : Fin n}
    (hb : C.Res b q) {d : Fin n} (ha : C.Ext a q d) : C.Ext b q d := by
  unfold Ctx.Ext at ha ⊢
  cases hq : C.top q with
  | none => rw [hq] at ha; exact ha
  | some c =>
    have hbc : b c ≠ none := by
      have hb' := hb
      unfold Ctx.Res at hb'
      rw [hq] at hb'
      exact hb'
    rw [hq] at ha
    have hc : C.Aff c := ((C.top_spec q c).mp hq).1
    dsimp only at ha ⊢
    rcases ha with ha | ⟨s, hs, hsd⟩
    · exact Or.inl ha
    · have hle := h c hc
      rw [hs] at hle
      cases hbv : b c with
      | none => exact absurd hbv hbc
      | some t =>
        rw [hbv] at hle
        exact Or.inr ⟨t, rfl, hle d hsd⟩

theorem Fo_mono {a b : Fin n → Option (Fin n → Prop)} (h : ∀ c, C.Aff c → Le (a c) (b c)) (w : Fin n) :
    Le (C.Fo a w) (C.Fo b w) := by
  unfold Ctx.Fo
  by_cases hb : ∃ q, C.Pred w q ∧ C.Res b q
  · have ha : ∃ q, C.Pred w q ∧ C.Res a q := by
      obtain ⟨q, hq, hr⟩ := hb
      exact ⟨q, hq, res_mono h hr⟩
    simp only [hb, ha, ↓reduceIte]
    show ∀ d, _ → _
    intro d hd
    rcases hd with rfl | hd
    · exact Or.inl rfl
    · exact Or.inr fun q hq hrb => ext_mono h hrb (hd q hq (res_mono h hrb))
  · simp only [hb, ↓reduceIte]
    exact Le.none_right _

/-- **Self-stability.**  After a move the popped node still satisfies its own equation (a node's term
depends on its own value only through supersets of it). -/
theorem Fo_self (val : Fin n → Option (Fin n → Prop)) (w : Fin n)
    (hmove : ¬ Le (val w) (C.Fo val w)) :
    Le (C.Fo val w) (C.Fo (WL.upd val w (C.Fo val w)) w) := by
  have hex : ∃ q, C.Pred w q ∧ C.Res val q := by
    apply Classical.byContradiction
    intro hn
    apply hmove
    unfold Ctx.Fo
    simp only [hn, ↓reduceIte]
    exact Le.none_right _
  have hv : C.Fo val w =
      some (fun d => d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d) := by
    unfold Ctx.Fo
    simp only [hex, ↓reduceIte]
  rw [hv]
  obtain ⟨V, hV⟩ : ∃ V : Fin n → Prop,
      V = (fun d => d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d) := ⟨_, rfl⟩
  rw [← hV]
  have hres : ∀ q, C.Res val q → C.Res (WL.upd val w (some V)) q := by
    intro q hq
    unfold Ctx.Res at hq ⊢
    cases hqt : C.top q with
    | none => trivial
    | some c =>
      rw [hqt] at hq
      dsimp only at hq ⊢
      by_cases hcw : c = w
      · rw [hcw, WL.upd_same]; exact Option.some_ne_none _
      · rw [WL.upd_ne _ hcw]; exact hq
  have hex' : ∃ q, C.Pred w q ∧ C.Res (WL.upd val w (some V)) q := by
    obtain ⟨q, hq, hr⟩ := hex
    exact ⟨q, hq, hres q hr⟩
  unfold Ctx.Fo
  simp only [hex', ↓reduceIte]
  show ∀ d, V d → _
  intro d hdV
  have hdV' := hdV
  have hdV2 : d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d := by
    rw [hV] at hdV; exact hdV
  rcases hdV2 with rfl | hd
  · exact Or.inl rfl
  · refine Or.inr fun q hq hrq => ?_
    unfold Ctx.Res at hrq
    unfold Ctx.Ext
    cases hqt : C.top q with
    | none =>
      have hr0 : C.Res val q := by unfold Ctx.Res; rw [hqt]; trivial
      have := hd q hq hr0
      unfold Ctx.Ext at this
      rw [hqt] at this
      exact this
    | some c =>
      rw [hqt] at hrq
      dsimp only at hrq ⊢
      by_cases hcw : c = w
      · rw [hcw]
        exact Or.inr ⟨V, WL.upd_same _ _ _, hdV'⟩
      · rw [WL.upd_ne _ hcw] at hrq ⊢
        have hr0 : C.Res val q := by unfold Ctx.Res; rw [hqt]; exact hrq
        have := hd q hq hr0
        unfold Ctx.Ext at this
        rw [hqt] at this
        exact this

end Ctx

open Classical in
/-- The rank of a value: the unresolved top is above every set; sets are ranked by cardinality. -/
@[expose] noncomputable def rk {n : Nat} : Option (Fin n → Prop) → Nat
  | none => n + 1
  | some s => (List.finRange n).countP (fun d => decide (s d))

open Classical in
theorem rk_lt {a b : Option (Fin n → Prop)} (h : Le a b) (h' : ¬ Le b a) : rk a < rk b := by
  cases a with
  | none => exact absurd (Le.none_right b) h'
  | some s =>
    cases b with
    | none =>
      have := List.countP_le_length (l := List.finRange n) (p := fun d => decide (s d))
      simp only [List.length_finRange] at this
      show (List.finRange n).countP (fun d => decide (s d)) < n + 1
      omega
    | some t =>
      have hex : ∃ e, t e ∧ ¬ s e :=
        Classical.byContradiction fun hn =>
          h' fun d hd => Classical.byContradiction fun hs => hn ⟨d, hd, hs⟩
      obtain ⟨e, te, nse⟩ := hex
      exact countP_lt_of_ssub (List.finRange n) s t h e (List.mem_finRange e) te nse

/-- The re-add policy of `SGL-ORIG`: on every change re-add every other affected node. -/
@[expose] def origRd (idx : List (Fin n)) : (Fin n → Option (Fin n → Prop)) → Fin n → Fin n → Prop :=
  fun _ w u => u ∈ idx ∧ u ≠ w

/-- **`SGL-ORIG` is an instance of the generic worklist theory.** -/
theorem orig_sys (C : Ctx n) (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    WL.Sys Le C.Fo idx (origRd idx) rk idx.length where
  refl := Le.refl
  trans := fun _ _ _ => Le.trans
  mono := fun _ _ h i _ => Ctx.Fo_mono (fun c hc => h c ((hidx c).mpr hc)) i
  self := fun val w _ hmove => Ctx.Fo_self val w hmove
  rdIdx := fun _ _ _ h => h.1
  rdSound := fun _ _ _ hu huw _ _ _ hn => absurd ⟨hu, huw⟩ hn
  rdCount := fun _ _ => WL.cntP_le _ _
  rank := fun _ _ h h' => rk_lt h h'
  nodup := hnd

end

end Dec

end Dom
