module

public import LNF.Irreducible.Propagate

public section

/-! Record-only `unpropagateIrreducible` (`irred:alg:unpropagate` with `evict = false`,
`irred:inline:unpropagation_program`) and its exactness on a forward-edge deletion
(`irred:thm:forward` (iii), deletion). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Remove `w` from `loopEntries[h][v]`. -/
@[expose] def dropRec (ms : MState) (h v w : Nat) : MState :=
  { ms with ent := fun h' e f => ms.ent h' e f ∧ ¬ (h' = h ∧ e = v ∧ f = w) }

open Classical in
/-- If `h` has no records left and was `IRREDUCIBLE`, demote it to `REDUCIBLE`. -/
@[expose] noncomputable def demoteIfEmpty (ms : MState) (h : Nat) : MState :=
  if ∃ e f, ms.ent h e f then ms
  else { ms with typ := fun u => if u = h ∧ ms.typ u = .irreducible then .reducible else ms.typ u }

open Classical in
/-- Algorithm `unpropagateIrreducible(h, v, w, false)`. -/
@[expose] noncomputable def unpropagate (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → MState
  | 0, _, ms => ms
  | _ + 1, none, ms => ms
  | n + 1, some h, ms =>
    if ∃ e f, ms.ent h e f then
      unpropagate hdr v w n (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
    else ms

section
variable {C : NConf Nat} {K : CState} {O : List Nat} {x y : Nat} {ms0 : MState}

/-- Post-state specification of the deletion walk. -/
def DelSpec (C : NConf Nat) (x y : Nat) (ms0 ms ms' : MState) (A : Nat → Prop) :
    Prop :=
  (∀ u, A u →
    (∀ e f, ms'.ent u e f ↔ Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
    (ms'.typ u = .irreducible ↔
      ∃ e f, Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
    (ms'.typ u ≠ .irreducible →
      (ms0.typ u ≠ .irreducible ∧ ms'.typ u = ms0.typ u) ∨
        (ms0.typ u = .irreducible ∧ ms'.typ u = .reducible))) ∧
  (∀ u, ¬ A u → ms'.typ u = ms.typ u ∧ ∀ e f, ms'.ent u e f ↔ ms.ent u e f)

theorem FwdSetup.del_records (S : FwdSetup C K O x y ms0) (nontree : C.jungle.parent y ≠ some x)
    (u e f : Nat) :
    Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e ∧ ¬ (f = x ∧ e = y) :=
  (forward_delete_exact C x y u S.fwd nontree).2 f e

theorem FwdSetup.del_unchanged (S : FwdSetup C K O x y ms0) (nontree : C.jungle.parent y ≠ some x)
    {u : Nat} (hx : C.jungle.Anc u x) (e f : Nat) :
    Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e := by
  rw [S.del_records nontree]
  constructor
  · exact fun r => r.1
  · intro r
    refine ⟨r, fun ⟨a, b⟩ => r.2.2.2 (a ▸ hx)⟩

theorem FwdSetup.del_outside (S : FwdSetup C K O x y ms0) (nontree : C.jungle.parent y ≠ some x)
    {u : Nat} (uO : u ∈ O) (out : ∀ p, K.hdr y = some p → ¬ Chain K p u) (e f : Nat) :
    Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e := by
  rw [S.del_records nontree]
  constructor
  · exact fun r => r.1
  · intro r
    refine ⟨r, fun ⟨a, b⟩ => ?_⟩
    rw [a, b] at r
    have ch : Chain K y u := (S.tb u y uO S.yO).mpr r.1
    cases ch with
    | refl _ => exact r.2.1 rfl
    | step hd rr => exact out _ hd rr

theorem demote_ent (ms : MState) (h : Nat) : (demoteIfEmpty ms h).ent = ms.ent := by
  unfold demoteIfEmpty
  split <;> rfl

theorem demote_typ_ne (ms : MState) {h u : Nat} (hu : u ≠ h) :
    (demoteIfEmpty ms h).typ u = ms.typ u := by
  unfold demoteIfEmpty
  split <;> simp [hu]

theorem demote_typ_has (ms : MState) {h : Nat} (hs : ∃ e f, ms.ent h e f) :
    (demoteIfEmpty ms h).typ = ms.typ := by
  unfold demoteIfEmpty
  simp [hs]

theorem demote_typ_none (ms : MState) {h : Nat} (hs : ¬ ∃ e f, ms.ent h e f)
    (ht : ms.typ h = .irreducible) : (demoteIfEmpty ms h).typ h = .reducible := by
  unfold demoteIfEmpty
  simp [hs, ht]

/-- Loop invariant of record-only `unpropagateIrreducible` on a forward-edge deletion. -/
theorem unprop_loop (S : FwdSetup C K O x y ms0) (nontree : C.jungle.parent y ≠ some x)
    (ex : C.edge x y) (μ : Nat → Nat) (hμ : ∀ v p, K.hdr v = some p → μ p < μ v) :
    ∀ (n h : Nat) (ms : MState), μ h < n → Chain K y h → h ≠ y →
      (∀ u, Chain K h u → ms.typ u = ms0.typ u ∧ ∀ e f, ms.ent u e f ↔ ms0.ent u e f) →
      DelSpec C x y ms0 ms (unpropagate K.hdr y x n (some h) ms) (fun u => Chain K h u) := by
  intro n
  induction n with
  | zero => intro h ms hlt; omega
  | succ n ih =>
    intro h ms hlt chy hne HA
    have hO : h ∈ O := S.chainO S.yO chy
    have LBy : LocalBody C.edge (C.jungle.Anc h) h y := (S.tb h y hO S.yO).mp chy
    have HAh := HA h (Chain.refl h)
    by_cases hent : ∃ e f, ms.ent h e f
    · have step_eq : unpropagate K.hdr y x (n + 1) (some h) ms =
          unpropagate K.hdr y x n (K.hdr h) (demoteIfEmpty (dropRec ms h y x) h) := by
        simp [unpropagate, hent]
      rw [step_eq]
      obtain ⟨ms2, hms2⟩ : ∃ m, m = demoteIfEmpty (dropRec ms h y x) h := ⟨_, rfl⟩
      rw [← hms2]
      have ms2ent : ∀ u e f, ms2.ent u e f ↔ ms.ent u e f ∧ ¬ (u = h ∧ e = y ∧ f = x) := by
        intro u e f
        rw [hms2, demote_ent]
        exact Iff.rfl
      have entH : ∀ e f, ms2.ent h e f ↔
          Records (removeEdge C.edge x y) (C.jungle.Anc h) h f e := by
        intro e f
        rw [ms2ent, S.del_records nontree, ← S.hent h hO e f, ← HAh.2 e f]
        constructor
        · rintro ⟨r, nq⟩; exact ⟨r, fun ⟨a, b⟩ => nq ⟨rfl, b, a⟩⟩
        · rintro ⟨r, nq⟩; exact ⟨r, fun ⟨_, b, a⟩ => nq ⟨a, b⟩⟩
      have typH : ms0.typ h = .irreducible := by
        rw [S.htyp h hO]
        obtain ⟨e, f, r⟩ := hent
        exact ⟨e, f, (HAh.2 e f).mp r⟩
      have msTyp : ms.typ h = .irreducible := by rw [HAh.1]; exact typH
      have ms2typNe : ∀ u, u ≠ h → ms2.typ u = ms.typ u := fun u hu => by
        rw [hms2, demote_typ_ne _ hu]; rfl
      have hs1 : (∃ e f, (dropRec ms h y x).ent h e f) ↔ ∃ e f, ms2.ent h e f := by
        rw [hms2, demote_ent]
      have irrH : ms2.typ h = .irreducible ↔
          ∃ e f, Records (removeEdge C.edge x y) (C.jungle.Anc h) h f e := by
        have exEnt : (∃ e f, ms2.ent h e f) ↔
            ∃ e f, Records (removeEdge C.edge x y) (C.jungle.Anc h) h f e := by
          constructor
          · rintro ⟨e, f, r⟩; exact ⟨e, f, (entH e f).mp r⟩
          · rintro ⟨e, f, r⟩; exact ⟨e, f, (entH e f).mpr r⟩
        by_cases hs : ∃ e f, ms2.ent h e f
        · have : ms2.typ h = ms.typ h := by
            rw [hms2, demote_typ_has _ (hs1.mpr hs)]; rfl
          exact ⟨fun _ => exEnt.mp hs, fun _ => by rw [this]; exact msTyp⟩
        · have : ms2.typ h = .reducible := by
            rw [hms2]
            exact demote_typ_none _ (fun q => hs (hs1.mp q)) msTyp
          exact ⟨fun q => by (rw [this] at q; cases q), fun q => absurd (exEnt.mpr q) hs⟩
      have typH2 : ms2.typ h = .irreducible ∨ ms2.typ h = .reducible := by
        by_cases hs : ∃ e f, ms2.ent h e f
        · left
          rw [hms2, demote_typ_has _ (hs1.mpr hs)]; exact msTyp
        · right
          rw [hms2]
          exact demote_typ_none _ (fun q => hs (hs1.mp q)) msTyp
      cases hh : K.hdr h with
      | none =>
        have above : ∀ u, Chain K h u → u = h := by
          intro u cu
          cases cu with
          | refl _ => rfl
          | step e _ => rw [hh] at e; cases e
        have eqr : unpropagate K.hdr y x n none ms2 = ms2 := by
          cases n <;> simp [unpropagate]
        rw [eqr]
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have uh := above u hu
          rw [uh]
          refine ⟨entH, irrH, fun ne => ?_⟩
          right
          refine ⟨typH, ?_⟩
          rcases typH2 with t | t
          · exact absurd t ne
          · exact t
        · have uh : u ≠ h := fun q => hu (by rw [q]; exact Chain.refl h)
          exact ⟨ms2typNe u uh, fun e f => by
            rw [ms2ent]; constructor
            · exact fun r => r.1
            · exact fun r => ⟨r, fun ⟨q, _⟩ => uh q⟩⟩
      | some p =>
        obtain ⟨ancp, pne, pO, plt⟩ := S.hdrAnc h p hh
        have mup := hμ h p hh
        have chp : Chain K h p := Chain.step hh (Chain.refl p)
        have chyp : Chain K y p := Chain.trans chy chp
        have prey := S.pre_lt chy hne
        have py : p ≠ y := fun q => by rw [q] at plt; omega
        have notback : ¬ Chain K p h := fun c => pne (S.antisym h p hO chp c).symm
        have hA' : ∀ u, Chain K p u → u ≠ h := fun u cu q => by rw [q] at cu; exact notback cu
        have HA2 : ∀ u, Chain K p u →
            ms2.typ u = ms0.typ u ∧ ∀ e f, ms2.ent u e f ↔ ms0.ent u e f := by
          intro u cu
          have uh := hA' u cu
          have hu := HA u (Chain.trans chp cu)
          refine ⟨by rw [ms2typNe u uh]; exact hu.1, fun e f => ?_⟩
          rw [ms2ent]
          constructor
          · exact fun r => (hu.2 e f).mp r.1
          · exact fun r => ⟨(hu.2 e f).mpr r, fun ⟨q, _⟩ => uh q⟩
        obtain ⟨R1, R2⟩ := ih p ms2 (by omega) chyp py HA2
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · by_cases uh : u = h
          · rw [uh]
            have nb : ¬ Chain K p h := notback
            obtain ⟨t, en⟩ := R2 h nb
            refine ⟨fun e f => (en e f).trans (entH e f), by rw [t]; exact irrH, fun ne => ?_⟩
            rw [t] at ne
            right
            refine ⟨typH, ?_⟩
            rw [t]
            rcases typH2 with t2 | t2
            · exact absurd t2 ne
            · exact t2
          · have cu : Chain K p u := by
              cases hu with
              | refl _ => exact absurd rfl uh
              | step e r => rw [hh] at e; cases e; exact r
            exact R1 u cu
        · have uh : u ≠ h := fun q => hu (by rw [q]; exact Chain.refl h)
          have ncu : ¬ Chain K p u := fun c => hu (Chain.trans chp c)
          obtain ⟨t, en⟩ := R2 u ncu
          refine ⟨by rw [t]; exact ms2typNe u uh, fun e f => ?_⟩
          rw [en e f, ms2ent]
          constructor
          · exact fun r => r.1
          · exact fun r => ⟨r, fun ⟨q, _⟩ => uh q⟩
    · -- no records at `h`: the walk stops, and `x ∈ T(h)` already
      have step_eq : unpropagate K.hdr y x (n + 1) (some h) ms = ms := by
        simp [unpropagate, hent]
      rw [step_eq]
      have ax : C.jungle.Anc h x := by
        refine Classical.byContradiction fun nx => hent ?_
        exact ⟨y, x, (HAh.2 y x).mpr ((S.hent h hO y x).mpr ⟨LBy, fun q => hne q.symm, ex, nx⟩)⟩
      refine ⟨fun u hu => ?_, fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩⟩
      have uO := S.chainO hO hu
      have axu : C.jungle.Anc u x := ancestor_trans' (S.chainAnc h u hO hu) ax
      have entEq : ∀ e f, ms.ent u e f ↔
          Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e :=
        fun e f => ((HA u hu).2 e f).trans
          ((S.hent u uO e f).trans (S.del_unchanged nontree axu e f).symm)
      refine ⟨entEq, ?_, fun ne => Or.inl ⟨by rw [← (HA u hu).1]; exact ne, (HA u hu).1⟩⟩
      rw [(HA u hu).1, S.htyp u uO]
      constructor
      · rintro ⟨e, f, r⟩; exact ⟨e, f, (entEq e f).mp ((HA u hu).2 e f |>.mpr r)⟩
      · rintro ⟨e, f, r⟩; exact ⟨e, f, ((HA u hu).2 e f).mp ((entEq e f).mpr r)⟩

/-- Exactness of record-only `unpropagateIrreducible(H[y], y, x)` on a forward-edge deletion:
afterwards the records are exactly those of the post-deletion graph and a stage is `IRREDUCIBLE`
iff it has a record; a stage that loses its last record is demoted to `REDUCIBLE`, and no other
type slot changes. -/
theorem unpropagate_forward_exact (S : FwdSetup C K O x y ms0)
    (nontree : C.jungle.parent y ≠ some x) (ex : C.edge x y)
    (μ : Nat → Nat) (hμ : ∀ v p, K.hdr v = some p → μ p < μ v) (n : Nat)
    (hn : μ y ≤ n) :
    let res := unpropagate K.hdr y x n (K.hdr y) ms0
    ∀ u, u ∈ O →
      (∀ e f, res.ent u e f ↔ Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u = .irreducible ↔
        ∃ e f, Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u ≠ .irreducible →
        (ms0.typ u ≠ .irreducible ∧ res.typ u = ms0.typ u) ∨
          (ms0.typ u = .irreducible ∧ res.typ u = .reducible)) := by
  intro res u uO
  have hres : res = unpropagate K.hdr y x n (K.hdr y) ms0 := rfl
  cases hh : K.hdr y with
  | none =>
    have eqr : unpropagate K.hdr y x n none ms0 = ms0 := by
      cases n <;> simp [unpropagate]
    have out : ∀ p, K.hdr y = some p → ¬ Chain K p u := fun p h => by rw [hh] at h; cases h
    have un := S.del_outside nontree uO out
    rw [hh, eqr] at hres
    rw [hres]
    refine ⟨fun e f => (S.hent u uO e f).trans (un e f).symm, ?_, fun ne => Or.inl ⟨ne, rfl⟩⟩
    rw [S.htyp u uO]
    constructor
    · rintro ⟨e, f, r⟩; exact ⟨e, f, (un e f).mpr ((S.hent u uO e f).mp r)⟩
    · rintro ⟨e, f, r⟩; exact ⟨e, f, (S.hent u uO e f).mpr ((un e f).mp r)⟩
  | some p =>
    obtain ⟨ancp, pne, pO, plt⟩ := S.hdrAnc y p hh
    have mup := hμ y p hh
    have chyp : Chain K y p := Chain.step hh (Chain.refl p)
    obtain ⟨R1, R2⟩ := unprop_loop S nontree ex μ hμ n p ms0 (by omega) chyp pne
      (fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩)
    rw [hh] at hres
    rw [hres]
    by_cases cu : Chain K p u
    · exact R1 u cu
    · have out : ∀ q, K.hdr y = some q → ¬ Chain K q u := fun q h => by
        rw [hh] at h; cases h; exact cu
      have un := S.del_outside nontree uO out
      obtain ⟨t, en⟩ := R2 u cu
      refine ⟨fun e f => (en e f).trans ((S.hent u uO e f).trans (un e f).symm), ?_,
        fun ne => Or.inl ⟨by rw [← t]; exact ne, t⟩⟩
      rw [t, S.htyp u uO]
      constructor
      · rintro ⟨e, f, r⟩; exact ⟨e, f, (un e f).mpr ((S.hent u uO e f).mp r)⟩
      · rintro ⟨e, f, r⟩; exact ⟨e, f, (S.hent u uO e f).mpr ((un e f).mp r)⟩

end

/-! The eviction variant (`evict = true`) of `unpropagateIrreducible`, used by Phase 4 of
`reparentIrreducibles` (`alg:unpropagate`, `alg:reparent`). It additionally stops once `v`'s
climbed representative is a direct member of `h`, and wipes every entry bucket at `h` keyed by
anything `v` itself currently tracks (the inherited copies `propagate`'s `addRecs` placed there).
Definitional only: `unpropagateGen_eq_unpropagate` checks it is consistent with the already-proved
record-only variant on `evict = false`; full Phase-4 correctness (`thm:r5`) remains open. -/

/-- Climb from `v` along `hdr` until landing on a vertex whose `hdr` is exactly `h`, or run out of
fuel (returning the last vertex reached, matching `findLoopHead`'s use as a representative probe). -/
@[expose] def findLoopHead (hdr : Nat → Option Nat) (h : Nat) : Nat → Nat → Nat
  | 0, v => v
  | n + 1, v =>
    if hdr v = some h then v
    else match hdr v with
      | some p => findLoopHead hdr h n p
      | none => v

/-- Drop `(v,w)` at `h`, and (eviction only) wipe every bucket at `h` keyed by anything `v`
currently tracks -- the inherited copies `addRecs` placed there while `v` was still beneath `h`. -/
@[expose] def dropRecEvict (ms : MState) (h v w : Nat) : MState :=
  { ms with ent := fun h' e f =>
      ms.ent h' e f ∧ ¬ (h' = h ∧ e = v ∧ f = w) ∧ ¬ (h' = h ∧ ∃ f', ms.ent v e f') }

/-- `dropRecEvict` only ever touches `ent` at `h` itself; every other header's dictionary is
untouched (`thm:r5`'s "discharge of the eviction-variant unpropagate effects on the
dictionaries"). -/
theorem dropRecEvict_frame (ms : MState) (h v w h' e f : Nat) (ne : h' ≠ h) :
    (dropRecEvict ms h v w).ent h' e f ↔ ms.ent h' e f := by
  unfold dropRecEvict
  simp [ne]

/-- Exact pointwise content of `dropRecEvict`'s own header `h`: the original entry, minus the
specific `(v,w)` pair and minus every pair sharing a key `v` currently tracks. -/
theorem dropRecEvict_at (ms : MState) (h v w e f : Nat) :
    (dropRecEvict ms h v w).ent h e f ↔
      ms.ent h e f ∧ ¬ (e = v ∧ f = w) ∧ ¬ (∃ f', ms.ent v e f') := by
  unfold dropRecEvict
  simp

/-- `dropRecEvict` never touches the type slots. -/
theorem dropRecEvict_typ (ms : MState) (h v w : Nat) : (dropRecEvict ms h v w).typ = ms.typ := rfl

open Classical in
/-- Algorithm `unpropagateIrreducible(h, v, w, evict)`. -/
@[expose] noncomputable def unpropagateGen (hdr : Nat → Option Nat) (v w : Nat) (evict : Bool) :
    Nat → Option Nat → MState → MState
  | 0, _, ms => ms
  | _ + 1, none, ms => ms
  | n + 1, some h, ms =>
    if ¬ (∃ e f, ms.ent h e f) then ms
    else if evict = true ∧ hdr (findLoopHead hdr h n v) = some h then ms
    else
      let ms1 := if evict = true then dropRecEvict ms h v w else dropRec ms h v w
      unpropagateGen hdr v w evict n (hdr h) (demoteIfEmpty ms1 h)

/-- On `evict = false`, the generalized program is exactly the already-proved record-only
`unpropagate` -- the eviction machinery contributes nothing when switched off. -/
theorem unpropagateGen_eq_unpropagate (hdr : Nat → Option Nat) (v w : Nat) :
    ∀ (fuel : Nat) (h : Option Nat) (ms : MState),
      unpropagateGen hdr v w false fuel h ms = unpropagate hdr v w fuel h ms := by
  intro fuel
  induction fuel with
  | zero => intro h ms; cases h <;> rfl
  | succ n ih =>
    intro h ms
    cases h with
    | none => rfl
    | some h =>
      unfold unpropagateGen unpropagate
      by_cases hent : ∃ e f, ms.ent h e f
      · rw [if_neg (not_not_intro hent), if_pos hent]
        simp only [Bool.false_eq_true, false_and, ite_false]
        exact ih (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
      · rw [if_pos hent, if_neg hent]

end LNF.Irreducible
