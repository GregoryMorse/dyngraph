module

public import LNF.Irreducible.DelCov
import LNF.Irreducible.ForestInvariants
public import LNF.Irreducible.DelDelta
import LNF.Irreducible.RestructureIns
import LNF.Irreducible.DetachExact

public section

/-! The literal Phase-1 candidate collector of Algorithm `alg:reparent` (tree-edge deletion branch)
and its coverage (`irred:thm:covdel`, `irred:thm:scan`).

`Phase1All` transcribes the pseudo-code: the scan is `(moved ∪ dom loopEntries) ∩ T'(top)`; for every
scanned `h` and every record `(w, v)` of `h` it adds `h` and the sources `w` that are now inside
`T'(h)`, and, when `v` left `T'(h)` (symptom A2), `h`, `v` and their tree paths to the nearest common
ancestor; for a header link that lost tree ancestry it adds `h`, its header and both tree paths. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The vertices on the tree path from `a` up to (and including) `c`, `c = nca(a, b)`. -/
@[expose] def OnPath (J : NJungle Nat) (c : Option Nat) (a h : Nat) : Prop :=
  J.Anc h a ∧ AncO J c (some h)

/-- `h` is added to `all` by the Phase-1 symptoms at a scanned vertex `k` (`scan k`). -/
@[expose] def Phase1AllOn (scan : Nat → Prop) (K : CState) (J : NJungle Nat) (h : Nat) : Prop :=
  ∃ k, scan k ∧
    ((K.ent k ≠ [] ∧ h = k) ∨
     (∃ w v, (w, v) ∈ K.ent k ∧ J.Anc k w ∧ h = w) ∨
     (∃ w v, (w, v) ∈ K.ent k ∧ ¬ J.Anc k v ∧ ∃ c, NcaO J c k v ∧
        (h = k ∨ h = v ∨ OnPath J c k h ∨ OnPath J c v h)) ∨
     (∃ p, K.hdr k = some p ∧ ¬ J.Anc p k ∧ ∃ c, NcaO J c k p ∧
        (h = k ∨ h = p ∨ OnPath J c k h ∨ OnPath J c p h)))

/-- The reduced scan of the tree-edge deletion branch: `(moved ∪ dom loopEntries) ∩ T'(top)`. -/
@[expose] def Phase1All (K : CState) (J : NJungle Nat) (top : Option Nat) (moved : Nat → Prop) (h : Nat) :
    Prop :=
  Phase1AllOn (fun k => AncO J top (some k) ∧ (moved k ∨ K.ent k ≠ [])) K J h

/-- The full scan `T'(top)`. -/
@[expose] def Phase1AllFull (K : CState) (J : NJungle Nat) (top : Option Nat) (h : Nat) : Prop :=
  Phase1AllOn (fun k => AncO J top (some k)) K J h

/-- **The reduced scan loses nothing (`irred:thm:scan`, tree-edge deletion).**  Every symptom of a
scanned vertex of `T'(top)` fires at an orphan or at a vertex with records, so the reduced scan
collects exactly what the full scan collects. -/
theorem phase1_reduced_eq_full {C C' : NConf Nat} {K : CState} {O : List Nat}
    {x y : Nat} {top : Option Nat} (R : DelCtx C C' K O x y top) (h : Nat) :
    Phase1All K C'.jungle top (fun k => C.jungle.Anc y k) h ↔ Phase1AllFull K C'.jungle top h := by
  constructor
  · rintro ⟨k, ⟨sk, _⟩, rest⟩; exact ⟨k, sk, rest⟩
  · rintro ⟨k, sk, rest⟩
    refine ⟨k, ⟨sk, ?_⟩, rest⟩
    rcases rest with ⟨ne, _⟩ | ⟨w, v, m, _⟩ | ⟨w, v, m, _⟩ | ⟨p, hp, nb, _⟩
    · exact Or.inr ne
    · exact Or.inr (List.ne_nil_of_mem m)
    · exact Or.inr (List.ne_nil_of_mem m)
    · have diff : ∃ q, ¬ (C'.jungle.Anc q k ↔ C.jungle.Anc q k) :=
        ⟨p, fun e => nb (e.mpr (R.hdrAnc k p hp).1)⟩
      exact (R.scancomp diff).2

/-- The reduced scan of the non-tree deletion branch: `dom loopEntries ∩ T(top)`. -/
@[expose] def Phase1AllNT (K : CState) (J : NJungle Nat) (top : Option Nat) (h : Nat) : Prop :=
  Phase1AllOn (fun k => AncO J top (some k) ∧ K.ent k ≠ []) K J h

/-- **Same-jungle deletion: a header link never breaks (symptom B is vacuous).**  `DelSet` fixes
the jungle (`D.jungle`), and laminarity pins every header of the PRE-state map to a tree ancestor
regardless of which edges produced it, so the broken-link symptom can never fire there. -/
theorem delSet_noB {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}
    (D : DelSet C C' verts O x y) {k p : Nat} (hp : (KK C verts O).hdr k = some p) :
    C'.jungle.Anc p k := by
  have lamC := (laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort').1
  have a := (lamC k p hp).1
  rwa [D.jungle] at a

/-- **Non-tree deletion: the record-domain scan loses nothing.**  The tree is unchanged, so a
pre-state header link never loses tree ancestry (symptom B cannot fire), and every other symptom
fires at a vertex with records. -/
theorem phase1_nt_reduced_eq_full {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}
    (D : DelSet C C' verts O x y) (top : Option Nat) (h : Nat) :
    Phase1AllNT (KK C verts O) C'.jungle top h ↔
      Phase1AllFull (KK C verts O) C'.jungle top h := by
  constructor
  · rintro ⟨k, ⟨sk, _⟩, rest⟩; exact ⟨k, sk, rest⟩
  · rintro ⟨k, sk, rest⟩
    refine ⟨k, ⟨sk, ?_⟩, rest⟩
    rcases rest with ⟨ne, _⟩ | ⟨w, v, m, _⟩ | ⟨w, v, m, _⟩ | ⟨p, hp, nb, _⟩
    · exact ne
    · exact List.ne_nil_of_mem m
    · exact List.ne_nil_of_mem m
    · exact absurd (delSet_noB D hp) nb

/-- **Deletion-side Phase-1 coverage against the literal collector.**  A stage that is not an
ancestor-or-self of the repair locus and whose value differs is in `all`. -/
theorem phase1_covers (C C' : NConf Nat) (verts : List Nat) {O : List Nat} {x y : Nat}
    {top : Option Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : DelCtx C C' (collapse (Flow.ofConfiguration C verts) O) O x y top) {h : Nat} (hO : h ∈ O)
    (ntop : ¬ AncO C'.jungle (some h) top) (d : Differs C C' h) :
    Phase1All (collapse (Flow.ofConfiguration C verts) O) C'.jungle top
      (fun k => C.jungle.Anc y k) h := by
  obtain ⟨k, sk, hk⟩ := covdel verts edgeIn parentIn memO sort R hO ntop d
  have scan : AncO C'.jungle top (some k) ∧
      ((fun k => C.jungle.Anc y k) k ∨ (collapse (Flow.ofConfiguration C verts) O).ent k ≠ []) := sk
  refine ⟨k, scan, ?_⟩
  rcases hk with ⟨w, v, rec, anc, hw⟩ | ⟨p, hp, nb, c, nca, rest⟩
  · -- the pre-state record `(w, v)` is stored at `k`
    have kv : k ∈ verts := by
      have lb := rec.1.2
      cases lb with
      | refl => exact absurd rfl rec.2.1
      | tail _ e => exact (edgeIn _ _ e.2.2).2
    have kO : k ∈ O := (memO k).mpr kv
    have m : (w, v) ∈ (collapse (Flow.ofConfiguration C verts) O).ent k :=
      ((records_exact C verts edgeIn parentIn memO sort kO).1 w v).mpr
        ⟨rec.2.1, rec.1, rec.2.2.1, rec.2.2.2⟩
    rcases hw with e | e
    · exact Or.inl ⟨List.ne_nil_of_mem m, e⟩
    · exact Or.inr (Or.inl ⟨w, v, m, anc, e⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c, nca, ?_⟩))
    rcases rest with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a1, a2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a1, a2⟩))


/-- The candidate set of the tree-edge deletion repair: the Phase-1 collection together with the
ancestors-or-self of the repair locus (rebuilt unconditionally by the dispatch tail). -/
@[expose] def CandSet (K : CState) (J : NJungle Nat) (top : Option Nat) (moved : Nat → Prop) (h : Nat) :
    Prop :=
  Phase1All K J top moved h ∨ AncO J (some h) top

/-- **Coverage of the candidate set.**  Every stage whose value differs is a candidate. -/
theorem candset_covers (C C' : NConf Nat) (verts : List Nat) {O : List Nat} {x y : Nat}
    {top : Option Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : DelCtx C C' (collapse (Flow.ofConfiguration C verts) O) O x y top) :
    ∀ p ∈ O, ¬ CandSet (collapse (Flow.ofConfiguration C verts) O) C'.jungle top
        (fun k => C.jungle.Anc y k) p → ¬ Differs C C' p := by
  intro p pO ncs d
  by_cases a : AncO C'.jungle (some p) top
  · exact ncs (Or.inr a)
  · exact ncs (Or.inl (phase1_covers C C' verts edgeIn parentIn memO sort R pO a d))

/-- **Closure of the candidate set under broken header links (the (B)-fire clause).**  If a
pre-state header link `k → p` lost tree ancestry, then `p` and every vertex on the two tree paths
to the nearest common ancestor are candidates. -/
theorem candset_hB {C C' : NConf Nat} {K : CState} {O : List Nat} {x y : Nat}
    {top : Option Nat} (R : DelCtx C C' K O x y top) :
    ∀ k p, K.hdr k = some p → ¬ C'.jungle.Anc p k →
      CandSet K C'.jungle top (fun k => C.jungle.Anc y k) p ∧
      ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q →
        CandSet K C'.jungle top (fun k => C.jungle.Anc y k) q := by
  intro k p hp nb
  have diff : ∃ q, ¬ (C'.jungle.Anc q k ↔ C.jungle.Anc q k) :=
    ⟨p, fun e => nb (e.mpr (R.hdrAnc k p hp).1)⟩
  have sk : ScanD C C' K top y k := R.scancomp diff
  have scan : AncO C'.jungle top (some k) ∧
      ((fun k => C.jungle.Anc y k) k ∨ K.ent k ≠ []) := sk
  obtain ⟨c0, nc0⟩ := nca_existsO C'.jungle k p
  refine ⟨Or.inl ⟨k, scan, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c0, nc0, Or.inr (Or.inl rfl)⟩))⟩, ?_⟩
  intro c nc q hq hc _
  refine Or.inl ⟨k, scan, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c, nc, ?_⟩))⟩
  rcases hq with a | a
  · exact Or.inr (Or.inr (Or.inl ⟨a, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hc⟩))

/-- The vertex whose header link broke is itself a candidate. -/
theorem candset_hBk {C C' : NConf Nat} {K : CState} {O : List Nat} {x y : Nat}
    {top : Option Nat} (R : DelCtx C C' K O x y top) :
    ∀ k p, K.hdr k = some p → ¬ C'.jungle.Anc p k →
      CandSet K C'.jungle top (fun k => C.jungle.Anc y k) k := by
  intro k p hp nb
  have diff : ∃ q, ¬ (C'.jungle.Anc q k ↔ C.jungle.Anc q k) :=
    ⟨p, fun e => nb (e.mpr (R.hdrAnc k p hp).1)⟩
  have sk : ScanD C C' K top y k := R.scancomp diff
  have scan : AncO C'.jungle top (some k) ∧
      ((fun k => C.jungle.Anc y k) k ∨ K.ent k ≠ []) := sk
  obtain ⟨c0, nc0⟩ := nca_existsO C'.jungle k p
  exact Or.inl ⟨k, scan, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c0, nc0,
    Or.inl rfl⟩))⟩


/-- The insertion-side collection: the full subtree `T'(y)` is scanned. -/
@[expose] def Phase1AllIns (K : CState) (J : NJungle Nat) (y : Nat) (h : Nat) : Prop :=
  Phase1AllOn (fun k => J.Anc y k) K J h

section
variable {C C' : NConf Nat} {x y : Nat}

/-- **Insertion-side Phase-1 coverage against the literal collector.**  A stage of `T'(y)` other
than `y` whose value differs is in `all`; the pure new seed is excluded by the chain-sink theorem
and the straddle walk. -/
theorem phase1ins_covers (verts : List Nat) {O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : R1Ctx C C' (collapse (Flow.ofConfiguration C verts) O) O x y) {h : Nat} (hO : h ∈ O)
    (hy : h ≠ y) (yh : C'.jungle.Anc y h) (d : Differs C C' h) :
    Phase1AllIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y h := by
  have U := R.upd
  have rec_to_ent : ∀ {k w v : Nat}, Records C.edge (C.jungle.Anc k) k w v →
      (w, v) ∈ (collapse (Flow.ofConfiguration C verts) O).ent k := by
    intro k w v rec
    have kv : k ∈ verts := by
      have lb := rec.1.2
      cases lb with
      | refl => exact absurd rfl rec.2.1
      | tail _ e => exact (edgeIn _ _ e.2.2).2
    exact ((records_exact C verts edgeIn parentIn memO sort ((memO k).mpr kv)).1 w v).mpr
      ⟨rec.2.1, rec.1, rec.2.2.1, rec.2.2.2⟩
  have fromCollected : Collected C C' (collapse (Flow.ofConfiguration C verts) O) y h →
      Phase1AllIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y h := by
    rintro ⟨k, sk, hk⟩
    refine ⟨k, sk, ?_⟩
    rcases hk with ⟨w, v, rec, anc, hw⟩ | ⟨p, hp, nb, c, nca, rest⟩
    · have m := rec_to_ent rec
      rcases hw with e | e
      · exact Or.inl ⟨List.ne_nil_of_mem m, e⟩
      · exact Or.inr (Or.inl ⟨w, v, m, anc, e⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c, nca, ?_⟩))
      rcases rest with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a1, a2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a1, a2⟩))
  rcases r1_coverage R hO hy yh d with c | ⟨a, ea, pa, npa⟩
  · exact fromCollected c
  · -- the pure new seed: excluded by the chain-sink theorem
    have ny : ¬ C'.jungle.Anc h y := fun hy' => hy (ancestor_antisymm' hy' yh)
    have ed' : C'.edge a h := (U.edge' a h).mpr (Or.inl ea)
    have lbA : LocalBody C'.edge (C'.jungle.Anc h) h a :=
      ⟨pa, Reach.tail Reach.refl ⟨pa, ancestor_refl' C'.jungle h, ed'⟩⟩
    have nlbA : ¬ LocalBody C.edge (C.jungle.Anc h) h a := fun l => npa l.1
    obtain ⟨c, cne, chc, lbc, nlbc⟩ := chain_sink_forced C C' verts edgeIn parentIn memO sort x y h hO
      (Or.inl ⟨U.edge', ny⟩) lbA nlbA
    have hl : ∀ v p, (collapse (Flow.ofConfiguration C verts) O).hdr v = some p → C.jungle.Anc p v :=
      fun v p e => (R.hdrAnc v p e).1
    have yc : C'.jungle.Anc y c := ancestor_trans' yh lbc.1
    have hscan : ∀ q, Chain (collapse (Flow.ofConfiguration C verts) O) h q →
        Chain (collapse (Flow.ofConfiguration C verts) O) q c → (q = h ∨ ¬ C'.jungle.Anc h q) →
        C'.jungle.Anc y q := by
      intro q _ qc _
      refine Classical.byContradiction fun nq => ?_
      have cq0 : C.jungle.Anc c q := chain_up hl qc
      have cq : C'.jungle.Anc c q := (U.scancomp nq c).mpr cq0
      exact nq (ancestor_trans' yc cq)
    have bc := straddle_a' (J := C'.jungle) (h := h) chc lbc.1 cne (Or.inl rfl) hscan
    obtain ⟨k, p, sk, hk, nb, cc, nca, rest⟩ := bc
    refine ⟨k, sk, Or.inr (Or.inr (Or.inr ⟨p, hk, nb, cc, nca, ?_⟩))⟩
    rcases rest with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a1, a2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a1, a2⟩))

end


section
variable {C C' : NConf Nat} {x y : Nat}

/-- The candidate set of a tree-adopting insertion: the Phase-1 collection over `T'(y)` together
with `y` and its `J'`-ancestors (rebuilt unconditionally by the dispatch tail). -/
@[expose] def CandSetIns (K : CState) (J : NJungle Nat) (y : Nat) (h : Nat) : Prop :=
  Phase1AllIns K J y h ∨ AncO J (some h) (some y)

/-- **Coverage of the insertion candidate set.**  Every stage whose value differs is a candidate. -/
theorem candset_ins_covers (verts : List Nat) {O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : R1Ctx C C' (collapse (Flow.ofConfiguration C verts) O) O x y) :
    ∀ p ∈ O, ¬ CandSetIns (collapse (Flow.ofConfiguration C verts) O) C'.jungle y p →
      ¬ Differs C C' p := by
  intro p pO ncs d
  have U := R.upd
  by_cases anc : AncO C'.jungle (some p) (some y)
  · exact ncs (Or.inr anc)
  · by_cases yp : C'.jungle.Anc y p
    · by_cases py : p = y
      · exact ncs (Or.inr (by rw [py]; exact ancO_refl _ _))
      · exact ncs (Or.inl (phase1ins_covers verts edgeIn parentIn memO sort R pO py yp d))
    · have ny : ¬ C'.jungle.Anc p y := fun h' => anc (ancO_some.mpr h')
      obtain ⟨_, bodies, recs⟩ := U.stage_unchanged p yp ny
      rcases d with ⟨v, nv⟩ | ⟨w, u, nr⟩
      · exact nv (bodies v).symm
      · exact nr ((recs w u).symm)

/-- **(B)-fire closure of the insertion candidate set.** -/
theorem candset_ins_hB (U : InsUpdate C C' x y) {K : CState}
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) :
    ∀ k p, K.hdr k = some p → ¬ C'.jungle.Anc p k →
      CandSetIns K C'.jungle y p ∧
      ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → CandSetIns K C'.jungle y q := by
  intro k p hp nb
  have sk : C'.jungle.Anc y k := U.broken_scanned (hdrAnc k p hp) nb
  obtain ⟨c0, nc0⟩ := nca_existsO C'.jungle k p
  refine ⟨Or.inl ⟨k, sk, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c0, nc0, Or.inr (Or.inl rfl)⟩))⟩, ?_⟩
  intro c nc q hq hc _
  refine Or.inl ⟨k, sk, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c, nc, ?_⟩))⟩
  rcases hq with a | a
  · exact Or.inr (Or.inr (Or.inl ⟨a, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hc⟩))

theorem candset_ins_hBk (U : InsUpdate C C' x y) {K : CState}
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) :
    ∀ k p, K.hdr k = some p → ¬ C'.jungle.Anc p k → CandSetIns K C'.jungle y k := by
  intro k p hp nb
  have sk : C'.jungle.Anc y k := U.broken_scanned (hdrAnc k p hp) nb
  obtain ⟨c0, nc0⟩ := nca_existsO C'.jungle k p
  exact Or.inl ⟨k, sk, Or.inr (Or.inr (Or.inr ⟨p, hp, nb, c0, nc0,
    Or.inl rfl⟩))⟩

end


/-- The three scan modes of Phase 1 of Algorithm `alg:reparent`. -/
inductive ScanMode
  | nonTree
  | treeDel (moved : Nat → Prop)
  | ins

/-- The scanned vertices: `dom(loopEntries) ∩ T(top)` for a non-tree deletion,
`(moved ∪ dom loopEntries) ∩ T(top)` for a tree-edge deletion, the full subtree `T(top)` on the
insertion side. -/
@[expose] def scanOf (K : CState) (J : NJungle Nat) (top : Option Nat) : ScanMode → Nat → Prop
  | .nonTree, k => AncO J top (some k) ∧ K.ent k ≠ []
  | .treeDel moved, k => AncO J top (some k) ∧ (moved k ∨ K.ent k ≠ [])
  | .ins, k => AncO J top (some k)

/-- **Phase 1 of Algorithm `alg:reparent`** (candidate collection): the symptoms (records gone
internal, non-ancestor record entries with their tree paths to the nearest common ancestor, broken
header links with their tree paths) collected over the scan of the update direction. -/
@[expose] def phase1Program (mode : ScanMode) (K : CState) (J : NJungle Nat) (top : Option Nat) (h : Nat) :
    Prop :=
  Phase1AllOn (scanOf K J top mode) K J h

theorem phase1Program_nonTree (K : CState) (J : NJungle Nat) (top : Option Nat) :
    phase1Program .nonTree K J top = Phase1AllNT K J top := rfl

theorem phase1Program_treeDel (K : CState) (J : NJungle Nat) (top : Option Nat)
    (moved : Nat → Prop) : phase1Program (.treeDel moved) K J top = Phase1All K J top moved := rfl

theorem phase1Program_ins (K : CState) (J : NJungle Nat) (y : Nat) :
    phase1Program .ins K J (some y) = Phase1AllIns K J y := by
  have : scanOf K J (some y) .ins = fun k => J.Anc y k :=
    funext fun k => propext ancO_some
  funext h
  unfold phase1Program Phase1AllIns
  rw [this]

end LNF.Irreducible
