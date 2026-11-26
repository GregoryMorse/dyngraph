module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.UpdateCases
import LNF.Irreducible.NonTreeDelete
import LNF.Irreducible.PrefixFacts

public section

/-! The non-tree (back/cross) and tree-edge update cases in the exactness format of `UpdateCases`.

Each case consumes the exact pre-state and the backend's update contract, and states the driver's
output -- the header map (written on `verts`) and the record/type dictionaries -- as `Exact` for the
post-state.  The Phase-3 claim lists are the vertices each stage's worklist pops (`popList`), the
back/cross insertion collector reads the post-state graph and the current records (`envReal`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- The Phase-3 claim list of stage `h` after the stages `done`: the vertices other than `h` its
worklist closure pops. -/
@[expose] noncomputable def popList (C C' : NConf Nat) (verts Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (F : Nat) (done : List Nat) (h : Nat) : List Nat :=
  verts.filter fun v => decide (v ≠ h ∧ p3Popped C C' verts Oc done All M h F F v)

open Classical in
/-- The collector of the back/cross insertion dispatch at a claim of `v` at stage `g`: post-state
predecessors, the current record dictionary of `v`, post-state back edges, and `findLoopHead`
against the dispatch's header map before `g`. -/
@[expose] noncomputable def envReal (C C' : NConf Nat) (verts O : List Nat) (x y n g _v : Nat) (m : MState) :
    CollEnv where
  pred z := verts.filter fun w => decide (C'.edge w z)
  recs u := recsOf verts m u
  isBack a b := (Flow.ofConfiguration C' verts).back a b = true
  flh f _ := flh (Flow.ofConfiguration C' verts).anc
    (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n f
  flhp f _ := flh (Flow.ofConfiguration C' verts).anc
    (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n f
  anc a b := C'.jungle.Anc a b

open Classical in
theorem mem_recsOfCells (verts : List Nat) (g : Nat → Nat → Prop) (z f : Nat) :
    (∃ Z, (z, Z) ∈ recsOfCells verts g ∧ f ∈ Z) ↔ z ∈ verts ∧ f ∈ verts ∧ g z f := by
  unfold recsOfCells
  constructor
  · rintro ⟨Z, hZ, fZ⟩
    obtain ⟨z', z'v, e⟩ := List.mem_filterMap.mp hZ
    by_cases em : (verts.filter fun f => decide (g z' f)) = []
    · rw [if_pos em] at e; cases e
    · rw [if_neg em] at e
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj e)
      subst h1; subst h2
      obtain ⟨fv, gf⟩ := List.mem_filter.mp fZ
      exact ⟨z'v, fv, of_decide_eq_true gf⟩
  · rintro ⟨zv, fv, gz⟩
    have fm : f ∈ verts.filter fun f => decide (g z f) := List.mem_filter.mpr ⟨fv, decide_eq_true gz⟩
    refine ⟨_, List.mem_filterMap.mpr ⟨z, zv, ?_⟩, fm⟩
    rw [if_neg (fun h => by rw [h] at fm; exact List.not_mem_nil fm)]

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- The popped lists satisfy the claim hypothesis of the repair theorems. -/
theorem popList_spec (D : P3Set C C' verts O Oc) (All : Nat → Prop) (M : Nat → Option Nat) (F : Nat)
    (R4 : ∀ done h R', O = done ++ h :: R' → R4Stage C C' verts O Oc done All M h F F) :
    ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ popList C C' verts Oc All M F done h ↔
      v ≠ h ∧ p3Popped C C' verts Oc done All M h F F v := by
  classical
  intro done h R' eq v
  unfold popList
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
  have e := (R4 done h R' eq).2.1 v hp.1 hp.2
  exact (D.memO v).mp (collapse_hdr_mem (ofConfiguration_good C' verts D.edgeIn D.parentIn)
    D.memO D.sort e)

theorem envReal_ok (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    EnvOk C' verts (envReal C C' verts O x y n) := by
  classical
  have ed' : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts := by
    intro a b e
    rcases (S.edge' a b).mp e with e | ⟨rfl, rfl⟩
    · exact S.edgeIn a b e
    · exact ⟨S.xv, S.yv⟩
  have hanc : ∀ a b, (Flow.ofConfiguration C' verts).anc a b = true ↔ C'.jungle.Anc a b :=
    ofConfiguration_anc C' verts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g v m f z
    show f ∈ verts.filter _ ↔ _
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨(ed' f z h).1, h⟩⟩
  · intro g v m e f h
    exact ((mem_recsOfCells verts (m.ent v) e f).mp h).2.2
  · intro g v m e f ev fv ent
    exact (mem_recsOfCells verts (m.ent v) e f).mpr ⟨ev, fv, ent⟩
  · intro g v m a b h
    have hb : (Flow.ofConfiguration C' verts).back a b = true := h
    unfold Flow.back at hb
    simp only [Bool.and_eq_true] at hb
    exact (hanc b a).mp hb.2
  · intro g v m f _
    obtain ⟨_, d2⟩ := dfoldReal_eq S n hn (O.idxOf g) (List.idxOf_le_length)
    show C'.jungle.Anc g (flh _ (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n f) ↔ _
    rw [d2]
    have hC : ∀ u p, Mf C C' verts O (O.take (O.idxOf g)) u = some p →
        (Flow.ofConfiguration C' verts).anc p u = true := mf_hC S _
    constructor
    · intro a
      have s := flh_anc_self (Flow.ofConfiguration C' verts).anc g
        (Mf C C' verts O (O.take (O.idxOf g)))
        (fun a => (hanc a a).mpr (ancestor_refl' C'.jungle a))
        (fun a b c h1 h2 => (hanc a c).mpr (ancestor_trans' ((hanc a b).mp h1) ((hanc b c).mp h2)))
        hC n f
      exact ancestor_trans' a ((hanc _ _).mp s)
    · exact flh_inside C'.jungle _ _ g hanc (fun u p e => (hanc p u).mp (hC u p e)) n f
  · intro g v m a b
    exact Iff.rfl

/-! ### Back and cross insertion -/

/-- The insertion setting of a same-jungle back or cross insertion. -/
theorem insSet_of (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (xv : x ∈ verts) (yv : y ∈ verts)
    (na : ¬ C.jungle.Anc x y) : InsSet C C' verts O x y :=
  ⟨hj, he, D.edgeIn', xv, yv, D.parentIn', D.memO, D.sortc, na⟩

/-- **Back or cross insertion** (same jungle, `x` not an ancestor of `y`): the walk
`propagateIrreducible(H[y], y, x)` and the dispatch over the affected stages leave the whole state
exact. -/
theorem nontree_insert_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (fuel n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    Exact C' verts O ⟨(dfoldReal C C' verts O x y n O).2,
      insRec C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel
        (envReal C C' verts O x y n) (realCl C C' verts O x y n) s.ms⟩ := by
  have S := insSet_of D hj he xv yv na
  obtain ⟨_, h2, h3⟩ := hs
  obtain ⟨R1, R2, R3⟩ := nontree_insert_real S nex _ (fun a b => ofConfiguration_anc C verts a b)
    s.ms h2 h3 nu hnu fuel (envReal_ok S n hn) n hn
  exact ⟨R3, R1, R2⟩

/-! ### Back and back-cross deletion -/

/-- The deletion setting of a same-jungle non-tree deletion. -/
theorem delSet_of (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b) (ex : C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) : DelSet C C' verts O x y := by
  refine ⟨hj.symm, fun a b => ?_, D.edgeIn, xv, yv, D.parentIn, D.memO, D.sort,
    by rw [hj]; exact na⟩
  show C.edge a b ↔ C'.edge a b ∨ (a = x ∧ b = y)
  rw [he a b]
  unfold removeEdge
  constructor
  · intro e
    by_cases q : a = x ∧ b = y
    · exact Or.inr q
    · exact Or.inl ⟨e, q⟩
  · rintro (⟨e, _⟩ | ⟨rfl, rfl⟩)
    · exact e
    · exact ex

/-- **Back or back-cross deletion** (same jungle, `x` not an ancestor of `y`): the record walk,
Phases 2-3 over the affected stages and the Phase-4 sweep seeded with `x` leave the whole state
exact. -/
theorem nontree_delete_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b) (ex : C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y)
    (s : LState) (hs : Exact C verts O s)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts O) C'.jungle (Aff C' x y) l M)
    (hl : ∀ v, Aff C' x y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (H : Nat) (hH : ∀ c, Aff C' x y c → C'.jungle.Anc H c)
    (wl0 : List Nat) (hx : x ∈ wl0) (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    Exact C' verts O
      ⟨onVerts verts (regSweep C C' verts O O (Aff C' x y) M (fun _ => True) F
        (ntVisited C' verts H
          (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F) n F nu s.ms) fuel wl0)),
       ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F) n F nu s.ms⟩ := by
  have DS := delSet_of D hj he ex xv yv na
  have nex : ¬ C'.edge x y := fun h => ((he x y).mp h).2 ⟨rfl, rfl⟩
  obtain ⟨_, h2, h3⟩ := hs
  have P := DS.p3
  have hcovB : ∀ p ∈ O, ¬ Aff C' x y p → ¬ BDiffers C C' p := fun p _ np => DS.body_keep np
  have hcl := popList_spec P (Aff C' x y) M F (fun done h R' eq =>
    r4_stage_full P (Aff C' x y) (del_hBk DS)
      ⟨ofConfiguration_good C' verts P.edgeIn P.parentIn, P.memO, eq, P.sort⟩ F F hF
      (Nat.le_refl F) hcovB (del_hB DS) run hl)
  obtain ⟨R1, R2, _, R4⟩ := nontree_delete_exact DS nex run hl F hF _ hcl n hn s.ms h2 h3 nu hnu H hH
    wl0 hx hwl fuel hfuel
  exact ⟨onVerts_eq C' verts D.edgeIn D.parentIn D.memO D.sort R4, R1, R2⟩

/-! ### Tree edges -/

/-- The insertion context of an adopting insertion over the exact pre-state collapse. -/
theorem r1Ctx_of (D : P3Set C C' verts O Oc) (U : InsUpdate C C' x y) :
    R1Ctx C C' (KK C verts Oc) Oc x y := by
  have lam := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  exact ⟨U, fun a b e => ⟨(D.memOc a).mpr (D.edgeIn' a b e).1, (D.memOc b).mpr (D.edgeIn' a b e).2⟩,
    lam.1, fun h u hO uO => transitive_body_configuration C verts D.edgeIn' D.parentIn' D.memOc
      D.sortc hO uO⟩

/-- **Adopting (tree-edge) insertion**: Phases 1-4 of `reparentIrreducibles(y)` with the candidate set
of `y` and its ancestors leave the whole state exact. -/
theorem tree_insert_case (D : P3Set C C' verts O Oc) (U : InsUpdate C C' x y)
    (s : LState) (hs : Exact C verts Oc s)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M)
    (hl : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (lw : List Nat) (hlw : ∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) :
    Exact C' verts O
      ⟨onVerts verts (regSweep C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
        (fun _ => True) F lw),
       delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
        (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms⟩ := by
  have R := r1Ctx_of D U
  obtain ⟨_, h2, h3⟩ := hs
  have hcl := popList_spec D _ M F (fun done h R' eq =>
    r4_full_ins_adopt D R ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
      F F hF (Nat.le_refl F) run hl)
  obtain ⟨R1, R2, R3⟩ := tree_insert_exact D R run hl F hF _ hcl n hn s.ms h2 h3 lw hlw
  exact ⟨onVerts_eq C' verts D.edgeIn D.parentIn D.memO D.sort R3, R1, R2⟩

/-- The deletion context of a tree-edge deletion over the exact pre-state collapse. -/
theorem delCtx_of (D : P3Set C C' verts O Oc) (U : DelUpdate C C' x y) {top : Option Nat}
    (topN : NcaO C'.jungle top x y)
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u)) :
    DelCtx C C' (KK C verts Oc) Oc x y top := by
  have lam := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  refine ⟨U, topN, d6, fun a b e => ⟨(D.memOc a).mpr (D.edgeIn' a b e).1,
    (D.memOc b).mpr (D.edgeIn' a b e).2⟩, lam.1, fun h u hO uO => transitive_body_configuration C
      verts D.edgeIn' D.parentIn' D.memOc D.sortc hO uO, fun h hO w u r => ?_⟩
  exact (ent_ne_iff C verts D.edgeIn' D.parentIn' D.memOc D.sortc hO).mpr ⟨u, w, r⟩

/-- **Tree-edge deletion**: Phases 1-4 of `reparentIrreducibles` at the backend's `top` with the
deletion candidate set leave the whole state exact. -/
theorem tree_delete_case (D : P3Set C C' verts O Oc) (U : DelUpdate C C' x y) {top : Option Nat}
    (topN : NcaO C'.jungle top x y)
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (s : LState) (hs : Exact C verts Oc s)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M)
    (hl : ∀ v, delCand C C' verts Oc y top v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0)
    (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    Exact C' verts O
      ⟨onVerts verts (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
        (delVisited C' verts top
          (delState C C' verts O Oc (delCand C C' verts Oc y top) M
            (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0)),
       delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms⟩ := by
  have R := delCtx_of D U topN d6
  obtain ⟨_, h2, h3⟩ := hs
  have hcl := popList_spec D _ M F (fun done h R' eq =>
    r4_full_tree_del D R ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
      F F hF (Nat.le_refl F) run hl)
  obtain ⟨R1, R2, _, R4⟩ := tree_delete_exact D R run hl F hF _ hcl n hn s.ms h2 h3 wl0 hseed hwl
    fuel hfuel
  exact ⟨onVerts_eq C' verts D.edgeIn D.parentIn D.memO D.sort R4, R1, R2⟩

end

end LNF.Irreducible
