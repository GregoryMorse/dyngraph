module

public import LNF.Irreducible.StateModel
import LNF.Irreducible.ForwardEdge
import LNF.Irreducible.LocalizationStatements
import LNF.Irreducible.ForestInvariants
import LNF.Irreducible.PrefixFacts

public section

/-! `cor:noop` at the level of the maintained state: an edge `(x, y)` with `x ∉ T(y)` whose
target lies in no stage's body (other than as the stage itself) leaves every header, type and
record unchanged, on insertion and on deletion alike. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {verts O : List Nat}

private theorem loop_key (t t' : LoopType) (h1 : t = .irreducible ↔ t' = .irreducible)
    (h2 : (t = .reducible ∨ t = .irreducible) ↔ (t' = .reducible ∨ t' = .irreducible))
    (h3 : t = .self ↔ t' = .self) : t = t' := by
  cases t <;> cases t' <;> simp_all

private theorem self_char (E F : Nat → Nat → Prop) (P Q : Nat → Nat → Prop) (hanc : P = Q)
    (x y : Nat) (nb : ¬ Q y x) (xy : x ≠ y)
    (hd : ∀ a b, (E a b ↔ F a b) ∨ (a = x ∧ b = y)) (h : Nat)
    (s : (∀ v, F v h → v ≠ h → ¬ Q h v) ∧ F h h) :
    (∀ v, E v h → v ≠ h → ¬ P h v) ∧ E h h := by
  subst hanc
  refine ⟨fun v e vh => ?_, ?_⟩
  · rcases hd v h with i | ⟨rfl, rfl⟩
    · exact s.1 v (i.mp e) vh
    · exact nb
  · rcases hd h h with i | ⟨a, b⟩
    · exact i.mpr s.2
    · exact absurd (a.symm.trans b) xy

/-- Two configurations with the same bodies, records and self-edge status have the same
headers, types and records. -/
theorem noop_gen (D D' : NConf Nat) (P : Nat → Prop)
    (edgeIn : ∀ a b, D.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → D.jungle.parent y = some p → p ∈ verts)
    (edgeIn' : ∀ a b, D'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn' : ∀ y p, y ∈ verts → D'.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => D.jungle.pre (some b) < D.jungle.pre (some a)))
    (sort' : O.Pairwise (fun a b => D'.jungle.pre (some b) < D'.jungle.pre (some a)))
    (hanc : D'.jungle.Anc = D.jungle.Anc)
    (hb : ∀ h w, LocalBody D'.edge (D.jungle.Anc h) h w ↔ LocalBody D.edge (D.jungle.Anc h) h w)
    (hr : ∀ h w u, (LocalBody D'.edge (D.jungle.Anc h) h u ∧ u ≠ h ∧ D'.edge w u ∧ ¬ D.jungle.Anc h w) ↔
      (LocalBody D.edge (D.jungle.Anc h) h u ∧ u ≠ h ∧ D.edge w u ∧ ¬ D.jungle.Anc h w))
    (hs : ∀ h, P h → (((∀ v, D'.edge v h → v ≠ h → ¬ D'.jungle.Anc h v) ∧ D'.edge h h) ↔
      ((∀ v, D.edge v h → v ≠ h → ¬ D.jungle.Anc h v) ∧ D.edge h h))) :
    (∀ w, (collapse (Flow.ofConfiguration D' verts) O).hdr w =
      (collapse (Flow.ofConfiguration D verts) O).hdr w) ∧
    (∀ h ∈ O, P h → (collapse (Flow.ofConfiguration D' verts) O).typ h =
      (collapse (Flow.ofConfiguration D verts) O).typ h) ∧
    (∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration D' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration D verts) O).ent h) := by
  have hb' : ∀ h w, LocalBody D'.edge (D'.jungle.Anc h) h w ↔
      LocalBody D.edge (D.jungle.Anc h) h w := fun h w => by rw [hanc]; exact hb h w
  have recs : ∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration D' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration D verts) O).ent h := by
    intro h hO w u
    have a := (records_exact D' verts edgeIn' parentIn' memO sort' hO).1 w u
    have b := (records_exact D verts edgeIn parentIn memO sort hO).1 w u
    rw [a, b, hanc]
    exact ⟨fun ⟨ug, lb, e, o⟩ =>
        let r := (hr h w u).mp ⟨lb, ug, e, o⟩; ⟨ug, r.1, r.2.2.1, r.2.2.2⟩,
      fun ⟨ug, lb, e, o⟩ =>
        let r := (hr h w u).mpr ⟨lb, ug, e, o⟩; ⟨ug, r.1, r.2.2.1, r.2.2.2⟩⟩
  refine ⟨fun w => ?_, fun h hO hP => ?_, recs⟩
  · by_cases wO : w ∈ O
    · have I := hdr_innermost D verts edgeIn parentIn memO sort wO
      have I' := hdr_innermost D' verts edgeIn' parentIn' memO sort' wO
      cases hk : (collapse (Flow.ofConfiguration D verts) O).hdr w with
      | none =>
        cases hk' : (collapse (Flow.ofConfiguration D' verts) O).hdr w with
        | none => rfl
        | some p' =>
          exfalso
          obtain ⟨wp, lb', _⟩ := I'.2 p' hk'
          have pO := ((laminarity D' verts edgeIn' parentIn' memO sort').1 w p' hk').2.2
          exact (I.1.mp hk) p' pO ⟨wp, (hb' p' w).mp lb'⟩
      | some p =>
        obtain ⟨wp, lb, inner⟩ := I.2 p hk
        have pO := ((laminarity D verts edgeIn parentIn memO sort).1 w p hk).2.2
        cases hk' : (collapse (Flow.ofConfiguration D' verts) O).hdr w with
        | none =>
          exfalso
          exact (I'.1.mp hk') p pO ⟨wp, (hb' p w).mpr lb⟩
        | some p' =>
          obtain ⟨wp', lb', inner'⟩ := I'.2 p' hk'
          have p'O := ((laminarity D' verts edgeIn' parentIn' memO sort').1 w p' hk').2.2
          have a1 : D.jungle.Anc p' p := inner p' p'O wp' ((hb' p' w).mp lb')
          have a2 : D'.jungle.Anc p p' := inner' p pO wp ((hb' p w).mpr lb)
          rw [hanc] at a2
          rw [ancestor_antisymm' a1 a2]
    · have n1 : (collapse (Flow.ofConfiguration D verts) O).hdr w = none := by
        cases hk : (collapse (Flow.ofConfiguration D verts) O).hdr w with
        | none => rfl
        | some p => exact absurd (collapse_hdr_mem (ofConfiguration_good D verts edgeIn parentIn)
            memO sort hk) wO
      have n2 : (collapse (Flow.ofConfiguration D' verts) O).hdr w = none := by
        cases hk : (collapse (Flow.ofConfiguration D' verts) O).hdr w with
        | none => rfl
        | some p => exact absurd (collapse_hdr_mem (ofConfiguration_good D' verts edgeIn' parentIn')
            memO sort' hk) wO
      rw [n1, n2]
  · have t1 := types_counts_exact D verts edgeIn parentIn memO sort hO
    have t2 := types_counts_exact D' verts edgeIn' parentIn' memO sort' hO
    have ent_ne : ((collapse (Flow.ofConfiguration D' verts) O).ent h ≠ []) ↔
        ((collapse (Flow.ofConfiguration D verts) O).ent h ≠ []) := by
      constructor
      · intro ne
        obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact List.ne_nil_of_mem ((recs h hO w u).mp m)
      · intro ne
        obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact List.ne_nil_of_mem ((recs h hO w u).mpr m)
    refine loop_key _ _ ?_ ?_ ?_
    · rw [t2.1, t1.1]; exact ent_ne
    · rw [t2.2.1, t1.2.1]
      constructor
      · rintro ⟨u, ug, lb⟩; exact ⟨u, ug, (hb' h u).mp lb⟩
      · rintro ⟨u, ug, lb⟩; exact ⟨u, ug, (hb' h u).mpr lb⟩
    · rw [t2.2.2.1, t1.2.2.1]
      rw [hanc] at *
      exact hs h hP

theorem noop_same (D D' : NConf Nat)
    (edgeIn : ∀ a b, D.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → D.jungle.parent y = some p → p ∈ verts)
    (edgeIn' : ∀ a b, D'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn' : ∀ y p, y ∈ verts → D'.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => D.jungle.pre (some b) < D.jungle.pre (some a)))
    (sort' : O.Pairwise (fun a b => D'.jungle.pre (some b) < D'.jungle.pre (some a)))
    (hanc : D'.jungle.Anc = D.jungle.Anc)
    (hb : ∀ h w, LocalBody D'.edge (D.jungle.Anc h) h w ↔ LocalBody D.edge (D.jungle.Anc h) h w)
    (hr : ∀ h w u, (LocalBody D'.edge (D.jungle.Anc h) h u ∧ u ≠ h ∧ D'.edge w u ∧ ¬ D.jungle.Anc h w) ↔
      (LocalBody D.edge (D.jungle.Anc h) h u ∧ u ≠ h ∧ D.edge w u ∧ ¬ D.jungle.Anc h w))
    (hs : ∀ h, ((∀ v, D'.edge v h → v ≠ h → ¬ D'.jungle.Anc h v) ∧ D'.edge h h) ↔
      ((∀ v, D.edge v h → v ≠ h → ¬ D.jungle.Anc h v) ∧ D.edge h h)) :
    (∀ w, (collapse (Flow.ofConfiguration D' verts) O).hdr w =
      (collapse (Flow.ofConfiguration D verts) O).hdr w) ∧
    (∀ h ∈ O, (collapse (Flow.ofConfiguration D' verts) O).typ h =
      (collapse (Flow.ofConfiguration D verts) O).typ h) ∧
    (∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration D' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration D verts) O).ent h) :=
  let r := noop_gen D D' (fun _ => True) edgeIn parentIn edgeIn' parentIn' memO sort sort' hanc
    hb hr (fun h _ => hs h)
  ⟨r.1, fun h hO => r.2.1 h hO trivial, r.2.2⟩

/-- `cor:noop` for insertion: headers, types and records are unchanged. -/
theorem noop_insert_state (C C' : NConf Nat) (x y : Nat)
    (hj : C'.jungle = C.jungle) (he : C'.edge = insertEdge C.edge x y)
    (nb : ¬ C.jungle.Anc y x) (xy : x ≠ y)
    (hnone : ∀ h, h ≠ y → ¬ LocalBody C.edge (C.jungle.Anc h) h y)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (xv : x ∈ verts) (yv : y ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ w, (collapse (Flow.ofConfiguration C' verts) O).hdr w =
      (collapse (Flow.ofConfiguration C verts) O).hdr w) ∧
    (∀ h ∈ O, (collapse (Flow.ofConfiguration C' verts) O).typ h =
      (collapse (Flow.ofConfiguration C verts) O).typ h) ∧
    (∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration C' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent h) := by
  have nu := fun h => noop_update C.jungle C.edge x y nb hnone h
  refine noop_same C C' edgeIn parentIn ?_ (by rw [hj]; exact parentIn) memO sort
    (by rw [hj]; exact sort) (by rw [hj]) ?_ ?_ ?_
  · intro a b e
    rw [he] at e
    rcases e with e | ⟨rfl, rfl⟩
    · exact edgeIn a b e
    · exact ⟨xv, yv⟩
  · intro h w; rw [he]; exact (nu h).1 w
  · intro h w u; rw [he]; exact (nu h).2.2.1 w u
  · intro h
    have hanc : C'.jungle.Anc = C.jungle.Anc := by rw [hj]
    have hd1 : ∀ a b, (C.edge a b ↔ C'.edge a b) ∨ (a = x ∧ b = y) := by
      intro a b
      by_cases p : a = x ∧ b = y
      · exact Or.inr p
      · left; rw [he]
        exact ⟨fun e => Or.inl e, fun e => by rcases e with e | e; exact e; exact absurd e p⟩
    have hd2 : ∀ a b, (C'.edge a b ↔ C.edge a b) ∨ (a = x ∧ b = y) :=
      fun a b => (hd1 a b).imp Iff.symm id
    exact ⟨fun s => self_char C.edge C'.edge _ _ hanc.symm x y (by rw [hanc]; exact nb) xy hd1 h s,
      fun s => self_char C'.edge C.edge _ _ hanc x y nb xy hd2 h s⟩

/-- `cor:noop` for deletion: headers, types and records are unchanged. -/
theorem noop_delete_state (C C' : NConf Nat) (x y : Nat)
    (hj : C'.jungle = C.jungle) (he : C'.edge = removeEdge C.edge x y)
    (nb : ¬ C.jungle.Anc y x) (xy : x ≠ y)
    (hnone : ∀ h, h ≠ y → ¬ LocalBody C.edge (C.jungle.Anc h) h y)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ w, (collapse (Flow.ofConfiguration C' verts) O).hdr w =
      (collapse (Flow.ofConfiguration C verts) O).hdr w) ∧
    (∀ h ∈ O, (collapse (Flow.ofConfiguration C' verts) O).typ h =
      (collapse (Flow.ofConfiguration C verts) O).typ h) ∧
    (∀ h ∈ O, ∀ w u, (w, u) ∈ (collapse (Flow.ofConfiguration C' verts) O).ent h ↔
      (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent h) := by
  have nu := fun h => noop_update C.jungle C.edge x y nb hnone h
  refine noop_same C C' edgeIn parentIn ?_ (by rw [hj]; exact parentIn) memO sort
    (by rw [hj]; exact sort) (by rw [hj]) ?_ ?_ ?_
  · intro a b e
    rw [he] at e
    exact edgeIn a b e.1
  · intro h w; rw [he]; exact (nu h).2.1 w
  · intro h w u; rw [he]; exact (nu h).2.2.2 w u
  · intro h
    have hanc : C'.jungle.Anc = C.jungle.Anc := by rw [hj]
    have hd1 : ∀ a b, (C.edge a b ↔ C'.edge a b) ∨ (a = x ∧ b = y) := by
      intro a b
      by_cases p : a = x ∧ b = y
      · exact Or.inr p
      · left; rw [he]
        exact ⟨fun e => ⟨e, p⟩, fun e => e.1⟩
    have hd2 : ∀ a b, (C'.edge a b ↔ C.edge a b) ∨ (a = x ∧ b = y) :=
      fun a b => (hd1 a b).imp Iff.symm id
    exact ⟨fun s => self_char C.edge C'.edge _ _ hanc.symm x y (by rw [hanc]; exact nb) xy hd1 h s,
      fun s => self_char C'.edge C.edge _ _ hanc x y nb xy hd2 h s⟩

/-- A driver that returns without touching its state keeps the representation invariant when
the collapse is unchanged. -/
theorem rep_transfer (C C' : NConf Nat) {M : AlgState}
    (R : Rep C verts O M)
    (h1 : ∀ w, (KK C' verts O).hdr w = (KK C verts O).hdr w)
    (h2 : ∀ h ∈ O, (KK C' verts O).typ h = (KK C verts O).typ h)
    (h3 : ∀ h ∈ O, ∀ w u, (w, u) ∈ (KK C' verts O).ent h ↔ (w, u) ∈ (KK C verts O).ent h) :
    Rep C' verts O M :=
  ⟨fun v => (R.hdr v).trans (h1 v).symm, fun h hO => (R.typ h hO).trans (h2 h hO).symm,
    fun h hO e f => (R.ent h hO e f).trans (h3 h hO f e).symm, R.dom,
    fun t => (R.counts t).trans (List.countP_congr (fun v vO => by simp [h2 v vO]))⟩

end

end LNF.Irreducible
