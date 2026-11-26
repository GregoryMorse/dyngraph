module

public import LNF.Irreducible.EncConf
public import LNF.Irreducible.RecordObsBound
public import LNF.Reducible.DfsSystem

public section

/-! L09/L04 closure (paper claims `irred:inline:reducible_delegation`, `irred:prop:worst`,
`irred:thm:o2o3`, the backend contract D1-D6): the irreducible driver run on the **actual output**
of the iterative DFS backend over a finite carrier.

Nothing about the post-configuration is assumed.  From a valid dense input `G` over a registered,
duplicate-free carrier `V` and the backend's actual output `cur` (`DfsSys.InsOut`/`DelOut`, with the
literal report contract), read through a code `enc` with left inverse `dec` (`EncConf`):

* the post-input is valid (the backend's own D1, `ins_exists`/`del_exists` with uniqueness);
* the coded pre/post configurations `encConf G`, `encConf cur` with the coded reverse preorders form
  a `P3Set` (`dfs_p3set`);
* the irreducible backend premise is *derived*: `IncBackend` from the report contract, D2's class and
  the backend's D5 (`dfsInsert_d5`), transported along the code (`ins_d5_transport`); `DecBackend`
  from the contract, D2's class, D3 and the backend's D6 (`dfsDelete_d6`, `del_d6_transport`), with
  the repair top the nearest common ancestor of `x, y` in the post-jungle;
* composed with `inc_update_structural`/`dec_update_structural`: from every exact pre-state an
  instrumented driver run exists, every run ends exact for the post-configuration, and every run plus
  the Phase-1 work costs at most `60·paperBound n m' R_s` and `240 (n+1)³ (m+m'+1)²`
  (`dfs_insert_driver`, `dfs_delete_driver`).  An exact pre-state always exists (`exact_exists`), and
  the backend output always exists (`dfs_insert_driver_exists`, `dfs_delete_driver_exists`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

universe u

/-- Every configuration has an exact maintained state (the canonical collapse and records). -/
theorem exact_exists (C : NConf Nat) (verts O : List Nat) : ∃ s, Exact C verts O s :=
  ⟨⟨(KK C verts O).hdr, ⟨(KK C verts O).typ, fun k e f => Records C.edge (C.jungle.Anc k) k f e⟩⟩,
    rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => rfl⟩

section
variable {V : Type u} {enc : V → Nat} {dec : Nat → V}

theorem encJungle_reach_iff (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (u w : V) :
    Reach (parentEdge (encJungle hdec J).parent) (some (enc u)) (some (enc w)) ↔
      Reach (parentEdge J.parent) (some u) (some w) := by
  rw [par_reach_some, par_reach_some]
  exact encJungle_anc_iff hdec J u w

/-- Parents agree at a natural when they agree at its carrier vertex. -/
theorem ePar_congr {J J' : Jungle V} {a : Nat} (h : J'.parent (dec a) = J.parent (dec a)) :
    ePar enc dec J' a = ePar enc dec J a := by
  unfold ePar
  split
  · rw [h]
  · rfl

theorem encConf_jungle_eq (hdec : ∀ v, dec (enc v) = v) {G cur : LNF.Reducible.CollapseInputs V}
    (vG : LNF.Reducible.ValidInput G) (vc : LNF.Reducible.ValidInput cur)
    (h : cur.jungle = G.jungle) : (encConf hdec cur vc).jungle = (encConf hdec G vG).jungle := by
  show encJungle hdec cur.jungle = encJungle hdec G.jungle
  rw [h]

/-- A path inside a coded region by coded edges is a carrier path inside the decoded region. -/
theorem inside_reach_dec (hdec : ∀ v, dec (enc v) = v) (G : LNF.Reducible.CollapseInputs V)
    (vG : LNF.Reducible.ValidInput G) (S : V → Prop) (P : Nat → Prop) (hP : ∀ v, P (enc v) → S v)
    (E : V → V → Prop) (hE : ∀ a b, G.edge a b = true → E a b) {u : V} {b : Nat}
    (r : Reach (inside (encConf hdec G vG).edge P) (enc u) b) :
    ∃ w, b = enc w ∧ Reach (inside E S) u w := by
  induction r with
  | refl => exact ⟨u, rfl, Reach.refl⟩
  | @tail c b _ st ih =>
    obtain ⟨m, rfl, hm⟩ := ih
    obtain ⟨pc, pb, _, hb, he⟩ := st
    rw [hdec] at he
    refine ⟨dec b, hb.symm, Reach.tail hm ⟨hP m pc, hP (dec b) (by rw [hb]; exact pb), hE _ _ he⟩⟩

/-! ### Insertion -/

theorem ins_edge' (hdec : ∀ v, dec (enc v) = v) {G cur : LNF.Reducible.CollapseInputs V}
    (vG : LNF.Reducible.ValidInput G) (vc : LNF.Reducible.ValidInput cur) {x0 y0 : V}
    [DecidableEq V]
    (he : ∀ a b, cur.edge a b = if a = x0 ∧ b = y0 then true else G.edge a b) (a b : Nat) :
    (encConf hdec cur vc).edge a b ↔ insertEdge (encConf hdec G vG).edge (enc x0) (enc y0) a b := by
  show (enc (dec a) = a ∧ enc (dec b) = b ∧ cur.edge (dec a) (dec b) = true) ↔
    ((enc (dec a) = a ∧ enc (dec b) = b ∧ G.edge (dec a) (dec b) = true) ∨ (a = enc x0 ∧ b = enc y0))
  rw [he]
  constructor
  · rintro ⟨ha, hb, e⟩
    by_cases c : dec a = x0 ∧ dec b = y0
    · exact Or.inr ⟨by rw [← ha, c.1], by rw [← hb, c.2]⟩
    · rw [if_neg c] at e; exact Or.inl ⟨ha, hb, e⟩
  · rintro (⟨ha, hb, e⟩ | ⟨rfl, rfl⟩)
    · refine ⟨ha, hb, ?_⟩
      split
      · rfl
      · exact e
    · refine ⟨by rw [hdec], by rw [hdec], ?_⟩
      rw [hdec, hdec]
      simp

/-- D5 of the backend, read on the coded configurations (`InsUpdate.d5`). -/
theorem ins_d5_transport (hdec : ∀ v, dec (enc v) = v) {G cur : LNF.Reducible.CollapseInputs V}
    (vG : LNF.Reducible.ValidInput G) (vc : LNF.Reducible.ValidInput cur) (y0 : V)
    (hsub : ∀ a b, G.edge a b = true → cur.edge a b = true)
    (D5 : ∀ h w, ¬ cur.jungle.Anc y0 h → ¬ cur.jungle.Anc h y0 → G.jungle.Anc h w →
      ¬ cur.jungle.Anc h w →
      ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) w h ∧
      ∀ v, v ≠ h → cur.edge w v = true →
        ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) v h) :
    ∀ h, (encConf hdec cur vc).jungle.parent h = (encConf hdec G vG).jungle.parent h →
      ¬ (encConf hdec cur vc).jungle.Anc (enc y0) h → ¬ (encConf hdec cur vc).jungle.Anc h (enc y0) →
      ∀ w, (encConf hdec G vG).jungle.Anc h w → ¬ (encConf hdec cur vc).jungle.Anc h w →
        ¬ LocalBody (encConf hdec G vG).edge ((encConf hdec G vG).jungle.Anc h) h w ∧
        ∀ b, LocalBody (encConf hdec G vG).edge ((encConf hdec G vG).jungle.Anc h) h b → b ≠ h →
          ¬ (encConf hdec G vG).edge w b := by
  intro h _ ny1 ny2 w hw nw
  by_cases hh : enc (dec h) = h
  · rw [← hh] at ny1 ny2 hw nw ⊢
    obtain ⟨w0, rfl, hw0⟩ := encJungle_anc_enc hdec G.jungle (dec h) hw
    have n1 : ¬ cur.jungle.Anc y0 (dec h) := fun a => ny1 ((encJungle_anc_iff hdec _ _ _).mpr a)
    have n2 : ¬ cur.jungle.Anc (dec h) y0 := fun a => ny2 ((encJungle_anc_iff hdec _ _ _).mpr a)
    have n3 : ¬ cur.jungle.Anc (dec h) w0 := fun a => nw ((encJungle_anc_iff hdec _ _ _).mpr a)
    have D := D5 (dec h) w0 n1 n2 hw0 n3
    have hP : ∀ v, (encConf hdec G vG).jungle.Anc (enc (dec h)) (enc v) → G.jungle.Anc (dec h) v :=
      fun v a => (encJungle_anc_iff hdec _ _ _).mp a
    refine ⟨fun lb => ?_, fun b lb bh e => ?_⟩
    · obtain ⟨h1, e1, r⟩ := inside_reach_dec hdec G vG _ _ hP _ hsub lb.2
      rw [code_inj hdec e1.symm] at r
      exact D.1 r
    · obtain ⟨_, hb, he⟩ := e
      obtain ⟨h1, e1, r⟩ := inside_reach_dec hdec G vG _ _ hP _ hsub
        (show Reach _ (enc (dec b)) _ by rw [hb]; exact lb.2)
      rw [code_inj hdec e1.symm] at r
      rw [hdec] at he
      refine D.2 (dec b) (fun q => bh ?_) (hsub _ _ he) r
      rw [← hb, q]
  · have := encJungle_anc_nimg hdec G.jungle hw hh
    subst this
    exact absurd Reach.refl nw

/-- **The insertion backend premise, derived from the DFS backend's actual output.** -/
theorem dfs_inc_backend [DecidableEq V] (hdec : ∀ v, dec (enc v) = v)
    (G : LNF.Reducible.CollapseInputs V) (vG : LNF.Reducible.ValidInput G)
    (reg : ∀ v, v ∈ G.vertices) (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V)
    (cur : LNF.Reducible.CollapseInputs V) (vc : LNF.Reducible.ValidInput cur)
    (moved : Option (List V)) (c : LNF.Reducible.InsertionReportContract G cur x0 y0 moved)
    (o : LNF.Reducible.DfsSys.InsOut G x0 y0 cur moved) :
    IncBackend (encConf hdec G vG) (encConf hdec cur vc) (enc x0) (enc y0) := by
  obtain ⟨_, hedge, hnone, hsome⟩ := c
  have edge' := ins_edge' hdec vG vc hedge
  have keepJ : moved = none → (encConf hdec cur vc).jungle = (encConf hdec G vG).jungle :=
    fun m => encConf_jungle_eq hdec vG vc (hnone m).2
  refine ⟨edge', ?_, fun e => keepJ ?_⟩
  · cases hm : moved with
    | none => exact Or.inl (keepJ hm)
    | some nodes =>
      obtain ⟨rt, mem, keep⟩ := hsome nodes hm
      obtain ⟨r, hr, hn, hs⟩ := o
      rw [LNF.Reducible.DfsIns.insIter_iff] at hr
      cases hf : LNF.Reducible.DfsIns.dfsInsert G x0 y0 with
      | none => rw [hr, hf] at hn; exact absurd (hn.mpr rfl) (by rw [hm]; simp)
      | some f =>
        obtain ⟨_, hpre, hpost, hpar⟩ := hs f (by rw [hr, hf])
        have hie : ∀ a b, cur.edge a b = true ↔ LNF.Reducible.DfsIns.insE G x0 y0 a b := by
          intro a b
          unfold LNF.Reducible.DfsIns.insE
          rw [hedge]
          by_cases q : a = x0 ∧ b = y0
          · simp [q]
          · rw [if_neg q]
            constructor
            · exact Or.inl
            · rintro (e | e)
              · exact e
              · exact absurd e q
        have D5 := LNF.Reducible.DfsIns.dfsInsert_d5 G vG reg dense x0 y0 f hf cur hpre hpost hpar hie
        have hsub : ∀ a b, G.edge a b = true → cur.edge a b = true := by
          intro a b e
          rw [hedge]
          split
          · rfl
          · exact e
        refine Or.inr ⟨edge', ?_, ?_, ins_d5_transport hdec vG vc y0 hsub D5⟩
        · show ePar enc dec cur.jungle (enc y0) = some (enc x0)
          rw [ePar_enc hdec, show cur.jungle.parent y0 = some x0 from rt]; rfl
        · intro u hu
          by_cases hi : enc (dec u) = u
          · have hne : cur.jungle.parent (dec u) ≠ G.jungle.parent (dec u) :=
              fun q => hu (ePar_congr q)
            have im : dec u ∈ nodes :=
              Classical.byContradiction fun n => hne (keep (dec u) n).symm
            have a := (mem (dec u)).mp im
            rw [← hi]
            exact (encJungle_anc_iff hdec _ _ _).mpr a
          · exact absurd (by
              show ePar enc dec cur.jungle u = ePar enc dec G.jungle u
              rw [ePar_nimg _ hi, ePar_nimg _ hi]) hu
  · have xy : x0 = y0 := code_inj hdec e
    subst xy
    have cls := LNF.Reducible.DfsSys.ins_class G cur x0 x0 moved o
    exact cls.mpr (by have := G.jungle.interval_valid (some x0); omega)

/-! ### Deletion -/

theorem del_edge' (hdec : ∀ v, dec (enc v) = v) {G cur : LNF.Reducible.CollapseInputs V}
    (vG : LNF.Reducible.ValidInput G) (vc : LNF.Reducible.ValidInput cur) {x0 y0 : V}
    [DecidableEq V]
    (he : ∀ a b, cur.edge a b = if a = x0 ∧ b = y0 then false else G.edge a b) (a b : Nat) :
    (encConf hdec cur vc).edge a b ↔ removeEdge (encConf hdec G vG).edge (enc x0) (enc y0) a b := by
  show (enc (dec a) = a ∧ enc (dec b) = b ∧ cur.edge (dec a) (dec b) = true) ↔
    ((enc (dec a) = a ∧ enc (dec b) = b ∧ G.edge (dec a) (dec b) = true) ∧ ¬ (a = enc x0 ∧ b = enc y0))
  rw [he]
  constructor
  · rintro ⟨ha, hb, e⟩
    by_cases c : dec a = x0 ∧ dec b = y0
    · rw [if_pos c] at e; cases e
    · rw [if_neg c] at e
      refine ⟨⟨ha, hb, e⟩, fun q => c ⟨?_, ?_⟩⟩
      · rw [q.1, hdec]
      · rw [q.2, hdec]
  · rintro ⟨⟨ha, hb, e⟩, nq⟩
    refine ⟨ha, hb, ?_⟩
    have c : ¬ (dec a = x0 ∧ dec b = y0) := fun q => nq ⟨by rw [← ha, q.1], by rw [← hb, q.2]⟩
    rw [if_neg c]; exact e

/-- D6 of the backend, read on the coded configurations (`DecBackend.d6`). -/
theorem del_d6_transport (hdec : ∀ v, dec (enc v) = v) {G cur : LNF.Reducible.CollapseInputs V}
    (vG : LNF.Reducible.ValidInput G) (vc : LNF.Reducible.ValidInput cur) (x0 y0 : V)
    (D6 : ∀ a, Reach (parentEdge cur.jungle.parent) a (some x0) →
      Reach (parentEdge cur.jungle.parent) a (some y0) →
      ∀ u, G.jungle.Anc y0 u → Reach (parentEdge cur.jungle.parent) a (some u))
    (inT : ∀ v, cur.jungle.parent v ≠ G.jungle.parent v → G.jungle.Anc y0 v)
    {top : Option Nat} (hn : NcaO (encConf hdec cur vc).jungle top (enc x0) (enc y0)) :
    ∀ u, (encConf hdec cur vc).jungle.parent u ≠ (encConf hdec G vG).jungle.parent u →
      AncO (encConf hdec cur vc).jungle top (some u) := by
  intro u hu
  have hi : enc (dec u) = u := Classical.byContradiction fun n => hu (by
    show ePar enc dec cur.jungle u = ePar enc dec G.jungle u
    rw [ePar_nimg _ n, ePar_nimg _ n])
  have hne : cur.jungle.parent (dec u) ≠ G.jungle.parent (dec u) := fun q => hu (ePar_congr q)
  have uT := inT (dec u) hne
  cases top with
  | none => exact Or.inl rfl
  | some t =>
    have toReach : ∀ z : V, AncO (encConf hdec cur vc).jungle (some t) (some (enc z)) →
        Reach (parentEdge (encJungle hdec cur.jungle).parent) (some t) (some (enc z)) := by
      intro z a
      rcases a with a | a
      · cases a
      · exact ((encJungle hdec cur.jungle).ancestry_real t (enc z)).mpr a
    have rx := toReach x0 hn.1
    have ht : enc (dec t) = t := Classical.byContradiction fun n => by
      rw [par_reach_some] at rx
      have := ePar_reach_nimg_left hdec cur.jungle n rx
      rw [this, hdec] at n
      exact n rfl
    rw [← ht] at rx
    have ry := toReach y0 hn.2.1
    rw [← ht] at ry
    have r := D6 (some (dec t)) ((encJungle_reach_iff hdec _ _ _).mp rx)
      ((encJungle_reach_iff hdec _ _ _).mp ry) (dec u) uT
    have r' := (encJungle_reach_iff hdec _ _ _).mpr r
    rw [ht, hi] at r'
    exact Or.inr (((encJungle hdec cur.jungle).ancestry_real t u).mp r')

/-- **The deletion backend premise, derived from the DFS backend's actual output**, with the repair
top the nearest common ancestor of `x, y` in the post-jungle. -/
theorem dfs_dec_backend [DecidableEq V] (hdec : ∀ v, dec (enc v) = v)
    (G : LNF.Reducible.CollapseInputs V) (vG : LNF.Reducible.ValidInput G)
    (reg : ∀ v, v ∈ G.vertices) (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V)
    (cur : LNF.Reducible.CollapseInputs V) (vc : LNF.Reducible.ValidInput cur)
    (moved : Option (List V)) (c : LNF.Reducible.DeletionReportContract G cur x0 y0 moved)
    (o : LNF.Reducible.DfsSys.DelOut G x0 y0 cur moved) :
    ∃ top, NcaO (encConf hdec cur vc).jungle top (enc x0) (enc y0) ∧
      DecBackend (encConf hdec G vG) (encConf hdec cur vc) (enc x0) (enc y0) top := by
  obtain ⟨top, hn⟩ := nca_existsO (encConf hdec cur vc).jungle (enc x0) (enc y0)
  have c' := c
  obtain ⟨hvert, hedge, hnone, hsome⟩ := c
  have cls := LNF.Reducible.DfsSys.del_class G cur x0 y0 moved o
  have treeOf : (encConf hdec G vG).jungle.parent (enc y0) = some (enc x0) →
      G.jungle.parent y0 = some x0 := by
    intro e
    have e' : ePar enc dec G.jungle (enc y0) = some (enc x0) := e
    rw [ePar_enc hdec] at e'
    cases q : G.jungle.parent y0 with
    | none => rw [q] at e'; cases e'
    | some p =>
      rw [q] at e'
      rw [code_inj hdec (Option.some.inj e')]
  have movedOf : G.jungle.parent y0 = some x0 → ∃ nodes, moved = some nodes := by
    intro t
    cases hm : moved with
    | none => exact absurd t (cls.mp hm)
    | some nodes => exact ⟨nodes, rfl⟩
  refine ⟨top, hn, del_edge' hdec vG vc hedge, fun nt => ?_, fun t u nu => ?_, fun _ => hn,
    fun t => ?_⟩
  · have hm : moved = none := cls.mpr (fun q => nt (by
      show ePar enc dec G.jungle (enc y0) = some (enc x0)
      rw [ePar_enc hdec, q]; rfl))
    exact encConf_jungle_eq hdec vG vc (hnone hm).2
  · obtain ⟨nodes, hm⟩ := movedOf (treeOf t)
    obtain ⟨_, mem, keep⟩ := hsome nodes hm
    show ePar enc dec cur.jungle u = ePar enc dec G.jungle u
    by_cases hi : enc (dec u) = u
    · refine ePar_congr (keep (dec u) (fun im => nu ?_)).symm
      rw [← hi]
      exact (encJungle_anc_iff hdec _ _ _).mpr ((mem (dec u)).mp im)
    · rw [ePar_nimg _ hi, ePar_nimg _ hi]
  · have tG := treeOf t
    obtain ⟨nodes, hm⟩ := movedOf tG
    obtain ⟨_, mem, keep⟩ := hsome nodes hm
    obtain ⟨r, hr, hn', hs⟩ := o
    rw [LNF.Reducible.DfsDel.delIterOut_iff] at hr
    cases hf : LNF.Reducible.DfsDel.dfsDelete G x0 y0 with
    | none => rw [hr, hf] at hn'; exact absurd (hn'.mpr rfl) (by rw [hm]; simp)
    | some f =>
      obtain ⟨_, hpre, _, hpar⟩ := hs f (by rw [hr, hf])
      have hde : cur.edge = LNF.Reducible.DfsDel.delEdge G x0 y0 := by
        funext a b
        rw [hedge]
        rfl
      have D6 := (LNF.Reducible.DfsDel.dfsDelete_d6 G vG reg dense x0 y0 tG f hf cur vc hvert hde
        hpre hpar).1
      exact del_d6_transport hdec vG vc x0 y0 D6
        (fun v hv => (mem v).mp (Classical.byContradiction fun n => hv (keep v n).symm)) hn

/-! ### The vertex lists -/

theorem dfs_p3set [DecidableEq V] (hdec : ∀ v, dec (enc v) = v)
    (G : LNF.Reducible.CollapseInputs V) (vG : LNF.Reducible.ValidInput G)
    (reg : ∀ v, v ∈ G.vertices) (nd : G.vertices.Nodup)
    (cur : LNF.Reducible.CollapseInputs V) (vc : LNF.Reducible.ValidInput cur)
    (hvert : cur.vertices = G.vertices) :
    P3Set (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
      ((LNF.Reducible.reversePreorder cur).map enc) ((LNF.Reducible.reversePreorder G).map enc) := by
  have inV : ∀ a : Nat, enc (dec a) = a → a ∈ G.vertices.map enc :=
    fun a h => List.mem_map.mpr ⟨dec a, reg _, h⟩
  have edgeIn : ∀ (I : LNF.Reducible.CollapseInputs V) (vI : LNF.Reducible.ValidInput I) a b,
      (encConf hdec I vI).edge a b → a ∈ G.vertices.map enc ∧ b ∈ G.vertices.map enc :=
    fun _ _ a b e => ⟨inV a e.1, inV b e.2.1⟩
  have parentIn : ∀ (I : LNF.Reducible.CollapseInputs V) (vI : LNF.Reducible.ValidInput I) y p,
      y ∈ G.vertices.map enc → (encConf hdec I vI).jungle.parent y = some p →
        p ∈ G.vertices.map enc := by
    intro I _ y p _ e
    obtain ⟨_, q, _, rfl⟩ := ePar_some I.jungle e
    exact List.mem_map.mpr ⟨q, reg _, rfl⟩
  have memRP : ∀ (I : LNF.Reducible.CollapseInputs V), I.vertices = G.vertices → ∀ v,
      v ∈ (LNF.Reducible.reversePreorder I).map enc ↔ v ∈ G.vertices.map enc := by
    intro I hI v
    constructor
    · intro h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨a, reg a, rfl⟩
    · intro h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      refine List.mem_map.mpr ⟨a, ?_, rfl⟩
      have P : (LNF.Reducible.reversePreorder I).Perm I.vertices := List.mergeSort_perm _ _
      exact P.mem_iff.mpr (by rw [hI]; exact reg a)
  have sortRP : ∀ (I : LNF.Reducible.CollapseInputs V) (vI : LNF.Reducible.ValidInput I),
      I.vertices = G.vertices →
      ((LNF.Reducible.reversePreorder I).map enc).Pairwise
        (fun a b => (encConf hdec I vI).jungle.pre (some b) < (encConf hdec I vI).jungle.pre (some a)) := by
    intro I _ hI
    have P : (LNF.Reducible.reversePreorder I).Perm I.vertices := List.mergeSort_perm _ _
    have Lnd : (LNF.Reducible.reversePreorder I).Nodup := P.nodup_iff.mpr (by rw [hI]; exact nd)
    rw [List.pairwise_map]
    refine ((LNF.Reducible.reversePreorder_order I).and Lnd).imp (fun {a b} hab => ?_)
    obtain ⟨hle, hne⟩ := hab
    show (encJungle hdec I.jungle).pre (some (enc b)) < (encJungle hdec I.jungle).pre (some (enc a))
    rw [encJungle_pre, encJungle_pre]
    have hne' : I.jungle.pre (some b) ≠ I.jungle.pre (some a) := fun e =>
      hne (Option.some.inj (I.jungle.pre_injective _ _ e)).symm
    omega
  exact ⟨edgeIn cur vc, parentIn cur vc, edgeIn G vG, parentIn G vG, memRP cur hvert,
    memRP G rfl, sortRP cur vc hvert, sortRP G vG rfl⟩

theorem enc_nodup (hdec : ∀ v, dec (enc v) = v) {l : List V} (nd : l.Nodup) : (l.map enc).Nodup :=
  List.Pairwise.map enc (fun _ _ h e => h (code_inj hdec e)) nd

/-! ### The composed roots -/

/-- **DFS insertion output → `NConf` backend → irreducible driver.**  For a valid dense input over a
registered duplicate-free carrier, an absent edge, and the backend's actual output `cur` with its
report: the output is valid, the coded configurations satisfy `P3Set` and the derived `IncBackend`,
and from every exact pre-state (one exists, `exact_exists`) instrumented driver runs exist, end exact
for the post-configuration, and cost at most the paper's closed form at `R_s = n(m+m')+1`. -/
theorem dfs_insert_driver [DecidableEq V] (hdec : ∀ v, dec (enc v) = v)
    (G : LNF.Reducible.CollapseInputs V) (vG : LNF.Reducible.ValidInput G)
    (reg : ∀ v, v ∈ G.vertices) (nd : G.vertices.Nodup)
    (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V) (fresh : G.edge x0 y0 = false)
    (cur : LNF.Reducible.CollapseInputs V) (moved : Option (List V))
    (c : LNF.Reducible.InsertionReportContract G cur x0 y0 moved)
    (o : LNF.Reducible.DfsSys.InsOut G x0 y0 cur moved) :
    ∃ vc : LNF.Reducible.ValidInput cur,
      IncBackend (encConf hdec G vG) (encConf hdec cur vc) (enc x0) (enc y0) ∧
      P3Set (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
        ((LNF.Reducible.reversePreorder cur).map enc) ((LNF.Reducible.reversePreorder G).map enc) ∧
      ∀ s, Exact (encConf hdec G vG) (G.vertices.map enc)
          ((LNF.Reducible.reversePreorder G).map enc) s →
        (∃ s' k, IncCostI (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
          ((LNF.Reducible.reversePreorder cur).map enc) ((LNF.Reducible.reversePreorder G).map enc)
          (enc x0) (enc y0) (G.vertices.map enc).length 0
          (Rs (G.vertices.map enc).length (edgeCount (encConf hdec G vG) (G.vertices.map enc))
            (edgeCount (encConf hdec cur vc) (G.vertices.map enc))) s s' k) ∧
        ∀ Rmax s' k, IncCostI (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
            ((LNF.Reducible.reversePreorder cur).map enc)
            ((LNF.Reducible.reversePreorder G).map enc) (enc x0) (enc y0)
            (G.vertices.map enc).length 0 Rmax s s' k →
          Exact (encConf hdec cur vc) (G.vertices.map enc)
            ((LNF.Reducible.reversePreorder cur).map enc) s' ∧
          ∀ (J : NJungle Nat) (scan : List Nat), scan.Nodup → (∀ v ∈ scan, v ∈ G.vertices.map enc) →
            k + phase1Run (KK (encConf hdec G vG) (G.vertices.map enc)
                ((LNF.Reducible.reversePreorder G).map enc)) J (G.vertices.map enc) scan ≤
              60 * paperBound (G.vertices.map enc).length
                (edgeCount (encConf hdec cur vc) (G.vertices.map enc))
                (Rs (G.vertices.map enc).length (edgeCount (encConf hdec G vG) (G.vertices.map enc))
                  (edgeCount (encConf hdec cur vc) (G.vertices.map enc))) ∧
            k + phase1Run (KK (encConf hdec G vG) (G.vertices.map enc)
                ((LNF.Reducible.reversePreorder G).map enc)) J (G.vertices.map enc) scan ≤
              240 * (((G.vertices.map enc).length + 1) * ((G.vertices.map enc).length + 1) *
                ((G.vertices.map enc).length + 1) *
                ((edgeCount (encConf hdec G vG) (G.vertices.map enc) +
                    edgeCount (encConf hdec cur vc) (G.vertices.map enc) + 1) *
                  (edgeCount (encConf hdec G vG) (G.vertices.map enc) +
                    edgeCount (encConf hdec cur vc) (G.vertices.map enc) + 1))) := by
  obtain ⟨cur0, moved0, c0, o0, v0, _⟩ := LNF.Reducible.DfsSys.ins_exists G vG reg dense x0 y0 fresh
  obtain ⟨e, _⟩ := LNF.Reducible.DfsSys.ins_unique G x0 y0 cur0 cur moved0 moved c0 o0 c o
  subst e
  have B := dfs_inc_backend hdec G vG reg dense x0 y0 cur0 v0 moved c o
  have D := dfs_p3set hdec G vG reg nd cur0 v0 c.1
  refine ⟨v0, B, D, fun s hs => ?_⟩
  have nex : ¬ (encConf hdec G vG).edge (enc x0) (enc y0) := by
    rw [encConf_edge]; rw [fresh]; simp
  exact inc_update_structural D B nex (List.mem_map.mpr ⟨x0, reg x0, rfl⟩)
    (List.mem_map.mpr ⟨y0, reg y0, rfl⟩) (enc_nodup hdec nd) s hs

/-- **DFS deletion output → `NConf` backend → irreducible driver** (as `dfs_insert_driver`; the repair
top is the post-jungle's nearest common ancestor of `x, y`). -/
theorem dfs_delete_driver [DecidableEq V] (hdec : ∀ v, dec (enc v) = v)
    (G : LNF.Reducible.CollapseInputs V) (vG : LNF.Reducible.ValidInput G)
    (reg : ∀ v, v ∈ G.vertices) (nd : G.vertices.Nodup)
    (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V) (present : G.edge x0 y0 = true)
    (cur : LNF.Reducible.CollapseInputs V) (moved : Option (List V))
    (c : LNF.Reducible.DeletionReportContract G cur x0 y0 moved)
    (o : LNF.Reducible.DfsSys.DelOut G x0 y0 cur moved) :
    ∃ (vc : LNF.Reducible.ValidInput cur) (top : Option Nat),
      NcaO (encConf hdec cur vc).jungle top (enc x0) (enc y0) ∧
      DecBackend (encConf hdec G vG) (encConf hdec cur vc) (enc x0) (enc y0) top ∧
      P3Set (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
        ((LNF.Reducible.reversePreorder cur).map enc) ((LNF.Reducible.reversePreorder G).map enc) ∧
      ∀ s, Exact (encConf hdec G vG) (G.vertices.map enc)
          ((LNF.Reducible.reversePreorder G).map enc) s →
        (∃ s' k, DecCostI (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
          ((LNF.Reducible.reversePreorder cur).map enc) ((LNF.Reducible.reversePreorder G).map enc)
          (enc x0) (enc y0) top (G.vertices.map enc).length 0
          (Rs (G.vertices.map enc).length (edgeCount (encConf hdec G vG) (G.vertices.map enc))
            (edgeCount (encConf hdec cur vc) (G.vertices.map enc))) s s' k) ∧
        ∀ Rmax s' k, DecCostI (encConf hdec G vG) (encConf hdec cur vc) (G.vertices.map enc)
            ((LNF.Reducible.reversePreorder cur).map enc)
            ((LNF.Reducible.reversePreorder G).map enc) (enc x0) (enc y0) top
            (G.vertices.map enc).length 0 Rmax s s' k →
          Exact (encConf hdec cur vc) (G.vertices.map enc)
            ((LNF.Reducible.reversePreorder cur).map enc) s' ∧
          ∀ (J : NJungle Nat) (scan : List Nat), scan.Nodup → (∀ v ∈ scan, v ∈ G.vertices.map enc) →
            k + phase1Run (KK (encConf hdec G vG) (G.vertices.map enc)
                ((LNF.Reducible.reversePreorder G).map enc)) J (G.vertices.map enc) scan ≤
              60 * paperBound (G.vertices.map enc).length
                (edgeCount (encConf hdec cur vc) (G.vertices.map enc))
                (Rs (G.vertices.map enc).length (edgeCount (encConf hdec G vG) (G.vertices.map enc))
                  (edgeCount (encConf hdec cur vc) (G.vertices.map enc))) ∧
            k + phase1Run (KK (encConf hdec G vG) (G.vertices.map enc)
                ((LNF.Reducible.reversePreorder G).map enc)) J (G.vertices.map enc) scan ≤
              240 * (((G.vertices.map enc).length + 1) * ((G.vertices.map enc).length + 1) *
                ((G.vertices.map enc).length + 1) *
                ((edgeCount (encConf hdec G vG) (G.vertices.map enc) +
                    edgeCount (encConf hdec cur vc) (G.vertices.map enc) + 1) *
                  (edgeCount (encConf hdec G vG) (G.vertices.map enc) +
                    edgeCount (encConf hdec cur vc) (G.vertices.map enc) + 1))) := by
  obtain ⟨cur0, moved0, c0, o0, v0, _⟩ := LNF.Reducible.DfsSys.del_exists G vG reg dense x0 y0
  obtain ⟨e, _⟩ := LNF.Reducible.DfsSys.del_unique G x0 y0 cur0 cur moved0 moved c0 o0 c o
  subst e
  obtain ⟨top, hn, B⟩ := dfs_dec_backend hdec G vG reg dense x0 y0 cur0 v0 moved c o
  have D := dfs_p3set hdec G vG reg nd cur0 v0 c.1
  refine ⟨v0, top, hn, B, D, fun s hs => ?_⟩
  have ex : (encConf hdec G vG).edge (enc x0) (enc y0) := (encConf_edge hdec G vG x0 y0).mpr present
  have childIn : ∀ u p, (encConf hdec G vG).jungle.parent u = some p → p ∈ G.vertices.map enc →
      u ∈ G.vertices.map enc := by
    intro u p e _
    exact List.mem_map.mpr ⟨dec u, reg _, (ePar_some G.jungle e).1⟩
  exact dec_update_structural D B ex (List.mem_map.mpr ⟨x0, reg x0, rfl⟩)
    (List.mem_map.mpr ⟨y0, reg y0, rfl⟩) childIn (enc_nodup hdec nd) s hs

/-- The backend output exists for every absent edge, so the composed insertion root is not vacuous. -/
theorem dfs_insert_driver_exists [DecidableEq V] (G : LNF.Reducible.CollapseInputs V)
    (vG : LNF.Reducible.ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V) (fresh : G.edge x0 y0 = false) :
    ∃ cur moved, LNF.Reducible.InsertionReportContract G cur x0 y0 moved ∧
      LNF.Reducible.DfsSys.InsOut G x0 y0 cur moved := by
  obtain ⟨cur, moved, c, o, _⟩ := LNF.Reducible.DfsSys.ins_exists G vG reg dense x0 y0 fresh
  exact ⟨cur, moved, c, o⟩

/-- The backend output exists for every deletion, so the composed deletion root is not vacuous. -/
theorem dfs_delete_driver_exists [DecidableEq V] (G : LNF.Reducible.CollapseInputs V)
    (vG : LNF.Reducible.ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : LNF.Reducible.DfsDel.JDense G.jungle) (x0 y0 : V) :
    ∃ cur moved, LNF.Reducible.DeletionReportContract G cur x0 y0 moved ∧
      LNF.Reducible.DfsSys.DelOut G x0 y0 cur moved := by
  obtain ⟨cur, moved, c, o, _⟩ := LNF.Reducible.DfsSys.del_exists G vG reg dense x0 y0
  exact ⟨cur, moved, c, o⟩

end

end LNF.Irreducible
