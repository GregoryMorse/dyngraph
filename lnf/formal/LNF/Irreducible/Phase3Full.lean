module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Tree
import LNF.Irreducible.PrefixFacts
import LNF.Irreducible.RebuildExact

public section

/-! The complete per-stage statement of R4 (`irred:thm:r4`): at every stage `h` of the post-state
construction, the Phase-3 worklist closure (seeds lifted by the normalized partial climb over the
maintained map) is exactly the construction's claimed set, claimed vertices receive final header `h`,
the record emission is exactly the construction's record set of the stage, and the type assignment
matches.  Instances: the same-jungle non-tree deletion, the tree-edge deletion and the adopting
tree-edge insertion. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The normalized partial climb over the maintained map of the processed stages `done`. -/
noncomputable abbrev p3Lift (C C' : NConf Nat) (verts Oc done : List Nat)
    (All : Nat → Prop) (M : Nat → Option Nat) (h F n : Nat) : Nat → Nat :=
  flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All M)
    (corrOf done All) (bodyOf' C' verts done All) h F n

/-- The vertices popped by the Phase-3 worklist closure at stage `h`. -/
noncomputable abbrev p3Popped (C C' : NConf Nat) (verts Oc done : List Nat)
    (All : Nat → Prop) (M : Nat → Option Nat) (h F n : Nat) : Nat → Prop :=
  Lfp (seeds (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
    (levelEmit (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
      (p3Lift C C' verts Oc done All M h F n))

/-- The complete per-stage statement of R4. -/
@[expose] def R4Stage (C C' : NConf Nat) (verts O Oc done : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (h F n : Nat) : Prop :=
  (∀ r, p3Popped C C' verts Oc done All M h F n r ↔
      Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b r)) ∧
  (∀ r, r ≠ h → p3Popped C C' verts Oc done All M h F n r →
      (collapse (Flow.ofConfiguration C' verts) O).hdr r = some h) ∧
  (∀ w u, ProgRec (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
      (p3Lift C C' verts Oc done All M h F n) (p3Popped C C' verts Oc done All M h F n) w u ↔
    (w, u) ∈ ((done ++ [h]).foldl (step (Flow.ofConfiguration C' verts)) CState.init).ent h) ∧
  (((done ++ [h]).foldl (step (Flow.ofConfiguration C' verts)) CState.init).typ h = .irreducible ↔
    ∃ w u, ProgRec (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
      (p3Lift C C' verts Oc done All M h F n) (p3Popped C C' verts Oc done All M h F n) w u)

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h : Nat}

/-- **R4, the complete per-stage statement.** -/
theorem r4_stage_full (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) :
    R4Stage C C' verts O Oc done All M h F n := by
  have L := normclimb_del_run D All hBk c F n hn hF hcov hB run hl
  exact ⟨fun r => rebuild_exact c L r, fun r rh lf => rebuild_hdr c L rh lf,
    fun w u => prog_rec_exact c L w u, prog_typ_irreducible c L⟩

end

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}
  {top : Option Nat}

/-- **R4, tree-edge deletion.** -/
theorem r4_full_tree_del (D : P3Set C C' verts O Oc)
    (R : DelCtx C C' (KK C verts Oc) Oc x y top)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle
      (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) l M)
    (hl : ∀ v, CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k) v → v ∈ l) :
    R4Stage C C' verts O Oc done (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) M h F n :=
  r4_stage_full D (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k))
    (candset_hBk R) c F n hn hF
    (fun p pO np => not_bdiffers (candset_covers C C' verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO) np))
    (candset_hB R) run hl

/-- **R4, adopting tree-edge insertion.** -/
theorem r4_full_ins_adopt (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M)
    (hl : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l) :
    R4Stage C C' verts O Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M h F n :=
  r4_stage_full D (CandSetIns (KK C verts Oc) C'.jungle y)
    (candset_ins_hBk R.upd (fun v p e => (R.hdrAnc v p e).1)) c F n hn hF
    (fun p pO np => not_bdiffers (candset_ins_covers verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO) np))
    (candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)) run hl

/-- **R4, same-jungle non-tree deletion** (candidate set: the stages of `y`'s post-state chain). -/
theorem r4_full_nontree_del (D : DelSet C C' verts O x y)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts O) C'.jungle
      (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) l M)
    (hl : ∀ v, LocalBody C'.edge (C'.jungle.Anc v) v y → v ∈ l) :
    R4Stage C C' verts O O done (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) M h F n :=
  r4_stage_full D.p3 (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) (del_hBk D) c F n hn hF
    (fun p _ nc => not_bdiffers (del_differs_cand D nc)) (del_hB D) run hl

/-- A tree ancestor of an in-`verts` vertex is itself in `verts`: climbing `J.parent` from a
registered vertex stays registered, by `parentIn` applied all the way up the `Anc` witness. -/
theorem anc_mem_of_target {J : NJungle Nat} {verts : List Nat}
    (parentIn : ∀ v p, v ∈ verts → J.parent v = some p → p ∈ verts) {a b : Nat}
    (path : J.Anc a b) : b ∈ verts → a ∈ verts := by
  induction path with
  | refl => exact id
  | @tail p q _ edge ih => exact fun hq => ih (parentIn q p hq edge)

/-- **The non-tree deletion candidate run exists outright, with full completeness.**  The
candidate set of `r4_full_nontree_del` (the stages of `y`'s post-state chain) is realized by an
explicit, exactly-matching, preorder-sorted list -- `O` filtered to that chain -- so `detachRun_exists`
builds the run, and membership in that same filtered list literally discharges the completeness
hypothesis `hl` that `r4_full_nontree_del` otherwise has to take on faith. This closes
`irred:alg:dec-driver`/`irred:thm:o5o6`'s non-tree-deletion chain-assembly gap: no witness needs to
be supplied from outside. -/
theorem del_nontree_run_exists {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}
    (D : DelSet C C' verts O x y) :
    ∃ l M, DetachRun (KK C verts O) C'.jungle
        (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) l M ∧
      ∀ v, LocalBody C'.edge (C'.jungle.Anc v) v y → v ∈ l := by
  classical
  have hK : ∀ v p, (KK C verts O).hdr v = some p → C'.jungle.Anc p v ∧ p ≠ v := by
    intro v p hp
    have lam := (laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort').1 v p hp
    rw [D.jungle] at lam
    exact ⟨lam.1, lam.2.1⟩
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memO D.sort'
  let All : Nat → Prop := fun p => LocalBody C'.edge (C'.jungle.Anc p) p y
  let vs := (O.filter (fun p => decide (All p))).reverse
  have hsort : vs.Pairwise (fun a b => C'.jungle.pre (some a) < C'.jungle.pre (some b)) := by
    show ((O.filter (fun p => decide (All p))).reverse).Pairwise _
    rw [List.pairwise_reverse]
    exact List.Pairwise.filter _ D.sort
  have hmem : ∀ v, All v ↔ v ∈ vs := by
    intro v
    show All v ↔ v ∈ (O.filter (fun p => decide (All p))).reverse
    rw [List.mem_reverse, List.mem_filter]
    constructor
    · intro hv
      exact ⟨(D.memO v).mpr (anc_mem_of_target (J := C'.jungle) D.parentIn hv.1 D.yv), by simpa using hv⟩
    · rintro ⟨_, hv⟩
      simpa using hv
  obtain ⟨M, run⟩ := detachRun_exists (del_hB D) acyc hK vs hsort hmem
  exact ⟨vs, M, run, fun v hv => (hmem v).mp hv⟩

/-- **R4, same-jungle non-tree deletion, fully self-contained.**  `r4_full_nontree_del` closed
with `del_nontree_run_exists`'s own witness: no run or completeness fact needs to come from
outside any more. -/
theorem r4_full_nontree_del_closed (D : DelSet C C' verts O x y)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F) :
    ∃ M, R4Stage C C' verts O O done (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) M h F n := by
  obtain ⟨l, M, run, hl⟩ := del_nontree_run_exists D
  exact ⟨M, r4_full_nontree_del D c F n hn hF run hl⟩

/-! ### Phase-2 runs on restructuring updates

After a tree-edge deletion or an adopting insertion a pre-state header need not be a post-state
ancestor, so `detachRun_exists`'s ancestry hypothesis can fail.  The climb still terminates: every
entry of the evolving map is a strict link of the pre-state chain, so the pre-state preorder
decreases along it. -/

/-- `climb_exists` with the termination measure read off any jungle `J0`. -/
theorem climb_exists_by {M : Nat → Option Nat} (J J0 : NJungle Nat) (lam : Option Nat)
    (hM : ∀ v p, M v = some p → J0.Anc p v ∧ p ≠ v) :
    ∀ a, ∃ r, Climb M J lam a r := by
  intro a
  cases a with
  | none => exact ⟨none, Climb.done⟩
  | some a0 =>
    have main : ∀ n, ∀ a, J0.pre (some a) ≤ n → ∃ r, Climb M J lam (some a) r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro a han
        by_cases hstop : AncO J (some a) lam
        · exact ⟨some a, Climb.stop hstop⟩
        · cases hMa : M a with
          | none =>
            refine ⟨none, Climb.up hstop ?_⟩
            rw [hMa]; exact Climb.done
          | some p =>
            obtain ⟨apv, pne⟩ := hM a p hMa
            have hle := anc_pre_le J0 apv
            have hne : J0.pre (some p) ≠ J0.pre (some a) :=
              fun e => pne (Option.some.inj (J0.pre_injective _ _ e))
            have hp : J0.pre (some p) < n := by omega
            obtain ⟨r, hr⟩ := ih (J0.pre (some p)) hp p (by omega)
            refine ⟨r, Climb.up hstop ?_⟩
            rw [hMa]; exact hr
    exact main (J0.pre (some a0)) a0 (by omega)

/-- `m_anc_of_run` relative to any jungle `J0` in which the pre-state headers are proper
ancestors. -/
theorem m_anc_of_run_by {K : CState} {J J0 : NJungle Nat} {All : Nat → Prop}
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (hK0 : ∀ v p, K.hdr v = some p → J0.Anc p v ∧ p ≠ v)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M)
    (v p : Nat) (hv : M v = some p) : J0.Anc p v ∧ p ≠ v := by
  obtain ⟨hout, hin⟩ := detach_run hB acyc run
  by_cases hl : v ∈ l
  · obtain ⟨hnone, hsome⟩ := hin v hl
    cases hk : K.hdr v with
    | none => rw [hnone hk] at hv; cases hv
    | some h1v =>
      obtain ⟨lamv, hlamv⟩ := nca_existsO J v h1v
      have hsig := hsome h1v lamv hk hlamv
      rw [hv] at hsig
      have hchain : Chain K h1v p := hsig.1.1
      have hancp : J0.Anc p h1v := chain_up (fun a b e => (hK0 a b e).1) hchain
      have hancw : J0.Anc h1v v := (hK0 v h1v hk).1
      refine ⟨ancestor_trans' hancp hancw, ?_⟩
      intro he
      exact (hK0 v h1v hk).2 (ancestor_antisymm' (he ▸ hancp) hancw).symm
  · rw [hout v hl] at hv
    exact hK0 v p hv

/-- **`DetachRun` exists**, with termination measured in any jungle `J0` in which the pre-state
headers are proper ancestors (`detachRun_exists` is the case `J0 = J`). -/
theorem detachRun_exists_by {K : CState} {J J0 : NJungle Nat} {All : Nat → Prop}
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (hK0 : ∀ v p, K.hdr v = some p → J0.Anc p v ∧ p ≠ v)
    (vs : List Nat) (hsort : vs.Pairwise (fun a b => J.pre (some a) < J.pre (some b)))
    (hmem : ∀ v, All v ↔ v ∈ vs) :
    ∃ M, DetachRun K J All vs M := by
  have main : ∀ k, k ≤ vs.length → ∃ M, DetachRun K J All (vs.take k) M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨K.hdr, by simpa using DetachRun.nil⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, run⟩ := ih (by omega)
      have hlt : k < vs.length := by omega
      have eq : vs = vs.take k ++ vs[k] :: vs.drop (k + 1) := by
        rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have tk : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
        rw [List.take_succ, List.getElem?_eq_getElem hlt]; simp
      have sort' := hsort
      rw [eq, List.pairwise_append, List.pairwise_cons] at sort'
      obtain ⟨sortTake, ⟨crossTail, sortTail⟩, crossAll⟩ := sort'
      have hvk : vs[k] ∈ vs := List.getElem_mem hlt
      have hpre : ∀ v ∈ vs.take k, J.pre (some v) < J.pre (some vs[k]) ∧ All v := fun v hv =>
        ⟨crossAll v hv vs[k] List.mem_cons_self, (hmem v).mpr (by rw [eq]; exact List.mem_append_left _ hv)⟩
      have hcov : ∀ v, All v → J.pre (some v) < J.pre (some vs[k]) → v ∈ vs.take k := by
        intro v hAv hvlt
        have hvvs : v ∈ vs := (hmem v).mp hAv
        rw [eq, List.mem_append, List.mem_cons] at hvvs
        rcases hvvs with hin | rfl | hin
        · exact hin
        · omega
        · exact absurd (crossTail v hin) (by omega)
      have haw : All vs[k] := (hmem vs[k]).mpr hvk
      rw [tk]
      cases hkw : K.hdr vs[k] with
      | none => exact ⟨_, DetachRun.snocN run hpre hcov haw hkw⟩
      | some h1 =>
        obtain ⟨lam, hlam⟩ := nca_existsO J vs[k] h1
        obtain ⟨s, hs⟩ := climb_exists_by J J0 lam (m_anc_of_run_by hB acyc hK0 run) (some h1)
        exact ⟨_, DetachRun.snocS run hpre hcov haw hkw hlam hs⟩
  obtain ⟨M, run⟩ := main vs.length (Nat.le_refl _)
  rw [List.take_length] at run
  exact ⟨M, run⟩

/-- Every vertex the Phase-1 symptoms collect is a vertex of the graph. -/
theorem phase1_mem_verts {C : NConf Nat} {J : NJungle Nat} {verts Oc : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOc : ∀ v, v ∈ Oc ↔ v ∈ verts)
    (sortc : Oc.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (parentJ : ∀ y p, y ∈ verts → J.parent y = some p → p ∈ verts)
    {scan : Nat → Prop} {h : Nat} (hp : Phase1AllOn scan (KK C verts Oc) J h) : h ∈ verts := by
  have good := ofConfiguration_good C verts edgeIn parentIn
  have entV : ∀ {k w v : Nat}, (w, v) ∈ (KK C verts Oc).ent k →
      k ∈ verts ∧ w ∈ verts ∧ v ∈ verts := by
    intro k w v m
    have kO : k ∈ Oc := Classical.byContradiction fun nk =>
      List.ne_nil_of_mem m (collapse_ent_outside _ _ k nk)
    have e := good.edgeVerts w v (fin_ent_edge good memOc sortc m)
    exact ⟨(memOc k).mp kO, e.1, e.2⟩
  have up : ∀ {c : Option Nat} {a : Nat}, OnPath J c a h → a ∈ verts → h ∈ verts :=
    fun op av => anc_mem_of_target parentJ op.1 av
  obtain ⟨k, _, cs⟩ := hp
  rcases cs with ⟨ne, rfl⟩ | ⟨w, v, m, _, rfl⟩ | ⟨w, v, m, _, c, _, hh⟩ | ⟨p, hk, _, c, _, hh⟩
  · obtain ⟨⟨w, v⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
    exact (entV m).1
  · exact (entV m).2.1
  · obtain ⟨kv, _, vv⟩ := entV m
    rcases hh with rfl | rfl | op | op
    · exact kv
    · exact vv
    · exact up op kv
    · exact up op vv
  · have kv : k ∈ verts := (memOc k).mp (collapse_hdr_mem good memOc sortc hk)
    have pv : p ∈ verts :=
      (memOc p).mp ((laminarity C verts edgeIn parentIn memOc sortc).1 k p hk).2.2
    rcases hh with rfl | rfl | op | op
    · exact kv
    · exact pv
    · exact up op kv
    · exact up op pv

/-- Every tree-deletion candidate is a vertex. -/
theorem candset_mem_verts (D : P3Set C C' verts O Oc)
    (R : DelCtx C C' (KK C verts Oc) Oc x y top) {v : Nat}
    (hc : CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k) v) : v ∈ verts := by
  rcases hc with p1 | a
  · exact phase1_mem_verts D.edgeIn' D.parentIn' D.memOc D.sortc D.parentIn p1
  · cases top with
    | none =>
      rcases a with e | ⟨l1, _⟩
      · cases e
      · have := C'.jungle.root_left v
        have := C'.jungle.interval_valid none
        omega
    | some t =>
      have xv : x ∈ verts := (D.edgeIn' x y (C.real_tree_edges x y R.upd.tree)).1
      exact anc_mem_of_target D.parentIn (ancestor_trans' (ancO_some.mp a) (ancO_some.mp R.topN.1)) xv

/-- Every adopting-insertion candidate is a vertex. -/
theorem candsetIns_mem_verts (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y) {v : Nat}
    (hc : CandSetIns (KK C verts Oc) C'.jungle y v) : v ∈ verts := by
  rcases hc with p1 | a
  · exact phase1_mem_verts D.edgeIn' D.parentIn' D.memOc D.sortc D.parentIn p1
  · have yv : y ∈ verts := (D.edgeIn x y (C'.real_tree_edges x y R.upd.adopt)).2
    exact anc_mem_of_target D.parentIn (ancO_some.mp a) yv

/-- A Phase-2 run over exactly the candidates, listed in post-state preorder, exists for any
candidate set of vertices closed under broken header links. -/
theorem p2_run_exists (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (hv : ∀ v, All v → v ∈ verts) :
    ∃ l M, DetachRun (KK C verts Oc) C'.jungle All l M ∧ ∀ v, All v → v ∈ l := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have hK0 : ∀ v p, (KK C verts Oc).hdr v = some p → C.jungle.Anc p v ∧ p ≠ v :=
    fun v p hp => ⟨(lamC.1 v p hp).1, (lamC.1 v p hp).2.1⟩
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  let vs := (O.filter (fun p => decide (All p))).reverse
  have hsort : vs.Pairwise (fun a b => C'.jungle.pre (some a) < C'.jungle.pre (some b)) := by
    show ((O.filter (fun p => decide (All p))).reverse).Pairwise _
    rw [List.pairwise_reverse]
    exact List.Pairwise.filter _ D.sort
  have hmem : ∀ v, All v ↔ v ∈ vs := by
    intro v
    show All v ↔ v ∈ (O.filter (fun p => decide (All p))).reverse
    rw [List.mem_reverse, List.mem_filter]
    constructor
    · intro h
      exact ⟨(D.memO v).mpr (hv v h), by simpa using h⟩
    · rintro ⟨_, h⟩
      simpa using h
  obtain ⟨M, run⟩ := detachRun_exists_by hB acyc hK0 vs hsort hmem
  exact ⟨vs, M, run, fun v h => (hmem v).mp h⟩

/-- **R4, tree-edge deletion, self-contained**: one Phase-2 map serves every stage, and no run or
completeness fact comes from outside. -/
theorem r4_full_tree_del_closed (D : P3Set C C' verts O Oc)
    (R : DelCtx C C' (KK C verts Oc) Oc x y top) (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F) :
    ∃ M, ∀ (done R' : List Nat) (h : Nat), Ctx (Flow.ofConfiguration C' verts) O done h R' →
      R4Stage C C' verts O Oc done
        (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) M h F n := by
  obtain ⟨l, M, run, hl⟩ := p2_run_exists D _ (candset_hB R) (fun v hc => candset_mem_verts D R hc)
  exact ⟨M, fun _ _ _ c => r4_full_tree_del D R c F n hn hF run hl⟩

/-- **R4, adopting insertion, self-contained.** -/
theorem r4_full_ins_adopt_closed (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y) (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F) :
    ∃ M, ∀ (done R' : List Nat) (h : Nat), Ctx (Flow.ofConfiguration C' verts) O done h R' →
      R4Stage C C' verts O Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M h F n := by
  obtain ⟨l, M, run, hl⟩ := p2_run_exists D _
    (candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)) (fun v hc => candsetIns_mem_verts D R hc)
  exact ⟨M, fun _ _ _ c => r4_full_ins_adopt D R c F n hn hF run hl⟩

end

end LNF.Irreducible
