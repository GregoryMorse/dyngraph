module

public import LNF.Irreducible.NonTreeInsertReal
import LNF.Irreducible.InsertFinal
import LNF.Irreducible.ForwardAlgorithm
import LNF.Irreducible.SetLocality
import LNF.Irreducible.SelfEdgeInsertion
import LNF.Irreducible.PrefixFacts

public section

/-! The update cases of the general driver in one exactness format (`irred:inline:complete_insertion`,
`irred:inline:complete_deletion`).

`Exact C verts O s` is invariant I1 for the maintained state `s`: the header map is the collapse's,
every record dictionary is the stage's record set, every loop type is the collapse's.  This file
restates the self-edge and forward-edge branches in that format; `kk_typ_char` reads every loop type
off records, bodies and the self loop. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The maintained state of the general driver: the header map, the record dictionaries and the loop
types. -/
structure LState where
  hdr : Nat → Option Nat
  ms : MState

/-- `s` is the exact maintained state of `C` (I1): the collapse's headers, the record sets, the
collapse's loop types. -/
@[expose] def Exact (C : NConf Nat) (verts O : List Nat) (s : LState) : Prop :=
  s.hdr = (KK C verts O).hdr ∧
  (∀ k ∈ verts, ∀ e f, s.ms.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e) ∧
  (∀ k ∈ verts, s.ms.typ k = (KK C verts O).typ k)

/-- A header map written on `verts` only. -/
@[expose] def onVerts (verts : List Nat) (M : Nat → Option Nat) : Nat → Option Nat :=
  fun u => if u ∈ verts then M u else none

/-- The self-edge type update: `a` becomes `b` at `x`, nothing else changes. -/
@[expose] def selfRetype (ms : MState) (x : Nat) (a b : LoopType) : MState :=
  { ms with typ := fun u => if u = x ∧ ms.typ x = a then b else ms.typ u }

section
variable (C : NConf Nat) (verts : List Nat)
  (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
  (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
  {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
  (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
include edgeIn parentIn memO sort

/-- No header off `verts`. -/
theorem kk_hdr_off {u : Nat} (nu : u ∉ verts) : (KK C verts O).hdr u = none := by
  cases h : (KK C verts O).hdr u with
  | none => rfl
  | some p =>
    exact absurd ((memO u).mp (collapse_hdr_mem (ofConfiguration_good C verts edgeIn parentIn) memO
      sort h)) nu

/-- A header map exact on `verts`, written on `verts` only, is the collapse's. -/
theorem onVerts_eq {M : Nat → Option Nat} (h : ∀ u ∈ verts, M u = (KK C verts O).hdr u) :
    onVerts verts M = (KK C verts O).hdr := by
  funext u
  unfold onVerts
  by_cases uv : u ∈ verts
  · rw [if_pos uv]; exact h u uv
  · rw [if_neg uv]; exact (kk_hdr_off C verts edgeIn parentIn memO sort uv).symm

open Classical in
/-- **The loop type, read off the configuration**: `IRREDUCIBLE` with records, else `REDUCIBLE` with
a body member besides the head, else `SELF` with a self loop, else `NONHEADER`. -/
theorem kk_typ_char {k : Nat} (kv : k ∈ verts) :
    (KK C verts O).typ k =
      if ∃ e f, Records C.edge (C.jungle.Anc k) k f e then .irreducible
      else if ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w then .reducible
      else if C.edge k k then .self else .nonheader := by
  have nd : O.Nodup := sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have kO : k ∈ O := (memO k).mpr kv
  rw [collapse_typ_retype (Flow.ofConfiguration C verts) nd kO]
  have e1 := ent_ne_iff C verts edgeIn parentIn memO sort kO
  have e2 := wl_ne_iff C verts edgeIn k
  unfold retype
  by_cases r : ∃ e f, Records C.edge (C.jungle.Anc k) k f e
  · rw [if_pos (e1.mpr r), if_pos r]
  · rw [if_neg (fun h => r (e1.mp h)), if_neg r]
    by_cases b : ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w
    · rw [if_neg (e2.mpr b), if_pos b]
    · have w0 : wlOf (Flow.ofConfiguration C verts) k = [] :=
        Classical.byContradiction fun h => b (e2.mp h)
      rw [if_pos w0, if_neg b]
      by_cases s : C.edge k k
      · rw [if_pos s, if_pos ((ofConfiguration_edge C verts k k).mpr s)]
      · rw [if_neg s, if_neg (fun h => s ((ofConfiguration_edge C verts k k).mp h))]

/-- The exact maintained state gives the forward walk's setup. -/
theorem fwdSetup_of_exact {x y : Nat} (fwd : C.jungle.Anc x y) (yv : y ∈ verts) (ms : MState)
    (h2 : ∀ k ∈ verts, ∀ e f, ms.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (h3 : ∀ k ∈ verts, ms.typ k = (KK C verts O).typ k) :
    FwdSetup C (KK C verts O) O x y ms := by
  obtain ⟨lam1, lam2, _, lam4⟩ := laminarity C verts edgeIn parentIn memO sort
  refine ⟨fwd, (memO y).mpr yv, fun a b e => (memO b).mpr (edgeIn a b e).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p e
    obtain ⟨a, b, c⟩ := lam1 v p e
    refine ⟨a, b, c, ?_⟩
    rcases Nat.lt_or_eq_of_le (anc_pre_le C.jungle a) with lt | eq
    · exact lt
    · exact absurd (Option.some.inj (C.jungle.pre_injective _ _ eq)) b
  · exact fun u h uO c1 c2 => lam4 u h uO c1 c2
  · exact fun h u hO uO => transitive_body_configuration C verts edgeIn parentIn memO sort hO uO
  · exact fun u h uO c => (lam2 u h uO c).1
  · exact fun u uO => h2 u ((memO u).mp uO)
  · intro u uO
    have uv := (memO u).mp uO
    rw [h3 u uv, collapse_typ_irreducible_iff_ent, ent_ne_iff C verts edgeIn parentIn memO sort uO]
    exact ⟨fun ⟨e, f, r⟩ => ⟨e, f, (h2 u uv e f).mpr r⟩, fun ⟨e, f, r⟩ => ⟨e, f, (h2 u uv e f).mp r⟩⟩

end

/-! ### Self loops -/

theorem lb_ins_self (E : Nat → Nat → Prop) (P : Nat → Prop) (h w x : Nat) :
    LocalBody (insertEdge E x x) P h w ↔ LocalBody E P h w := by
  unfold LocalBody
  refine and_congr_right fun _ => ?_
  by_cases px : P x
  · rw [inside_insert_eq E P x x px px]; exact reach_insert_iff Reach.refl
  · rw [inside_insert_off_target E P x x px]

theorem rec_ins_self (E : Nat → Nat → Prop) (P : Nat → Prop) (h f e x : Nat) :
    Records (insertEdge E x x) P h f e ↔ Records E P h f e := by
  unfold Records
  rw [lb_ins_self]
  constructor
  · rintro ⟨lb, ne, ed | ⟨rfl, rfl⟩, np⟩
    · exact ⟨lb, ne, ed, np⟩
    · exact absurd lb.1 np
  · rintro ⟨lb, ne, ed, np⟩
    exact ⟨lb, ne, Or.inl ed, np⟩

theorem ins_remove_self {E : Nat → Nat → Prop} {x : Nat} (ex : E x x) :
    insertEdge (removeEdge E x x) x x = E := by
  funext a b
  apply propext
  unfold insertEdge removeEdge
  constructor
  · rintro (⟨e, _⟩ | ⟨rfl, rfl⟩)
    · exact e
    · exact ex
  · intro e
    by_cases q : a = x ∧ b = x
    · exact Or.inr q
    · exact Or.inl ⟨e, q⟩

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- Same jungle, bodies unchanged at every stage: the collapse headers agree. -/
theorem hdr_same_of_lb (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (lb : ∀ k w, LocalBody C'.edge (C'.jungle.Anc k) k w ↔ LocalBody C.edge (C.jungle.Anc k) k w) :
    (KK C verts O).hdr = (KK C' verts O).hdr := by
  funext u
  by_cases uv : u ∈ verts
  · exact hdr_determined C C' verts D.edgeIn' D.parentIn' D.edgeIn D.parentIn D.memO D.sortc D.sort
      (fun a b => by rw [hj]) (fun h w => (lb h w).symm) ((D.memO u).mpr uv)
  · rw [kk_hdr_off C verts D.edgeIn' D.parentIn' D.memO D.sortc uv,
      kk_hdr_off C' verts D.edgeIn D.parentIn D.memO D.sort uv]

open Classical in
/-- Types agree where records, bodies and the self loop agree. -/
theorem typ_same_of (D : P3Set C C' verts O O) {k : Nat} (kv : k ∈ verts)
    (hr : (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) ↔
      ∃ e f, Records C.edge (C.jungle.Anc k) k f e)
    (hb : (∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w) ↔
      ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w)
    (hs : C'.edge k k ↔ C.edge k k) :
    (KK C' verts O).typ k = (KK C verts O).typ k := by
  rw [kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv,
    kk_typ_char C verts D.edgeIn' D.parentIn' D.memO D.sortc kv]
  simp only [hr, hb, hs]

/-- **Self-loop insertion**: only the type of `x` moves, `NONHEADER` to `SELF`. -/
theorem self_insert_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x x a b) (nx : ¬ C.edge x x)
    (s : LState) (hs : Exact C verts O s) :
    Exact C' verts O ⟨s.hdr, selfRetype s.ms x .nonheader .self⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hE : C'.edge = insertEdge C.edge x x := funext fun a => funext fun b => propext (he a b)
  have hrec : ∀ k f e, Records C'.edge (C'.jungle.Anc k) k f e ↔
      Records C.edge (C.jungle.Anc k) k f e := by
    intro k f e; rw [hE, hj]; exact rec_ins_self _ _ _ _ _ _
  have lb : ∀ k w, LocalBody C'.edge (C'.jungle.Anc k) k w ↔
      LocalBody C.edge (C.jungle.Anc k) k w := by
    intro k w; rw [hE, hj]; exact lb_ins_self _ _ _ _ _
  refine ⟨h1.trans (hdr_same_of_lb D hj lb), fun k kv e f => (h2 k kv e f).trans (hrec k f e).symm,
    fun k kv => ?_⟩
  have hr : (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) ↔
      ∃ e f, Records C.edge (C.jungle.Anc k) k f e :=
    ⟨fun ⟨e, f, r⟩ => ⟨e, f, (hrec k f e).mp r⟩, fun ⟨e, f, r⟩ => ⟨e, f, (hrec k f e).mpr r⟩⟩
  have hb : (∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w) ↔
      ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w :=
    ⟨fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mp l⟩, fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mpr l⟩⟩
  show (if k = x ∧ s.ms.typ x = .nonheader then .self else s.ms.typ k) = _
  by_cases kx : k = x
  · subst kx
    have sk : C'.edge k k := (he k k).mpr (Or.inr ⟨rfl, rfl⟩)
    have pre := h3 k kv
    rw [kk_typ_char C verts D.edgeIn' D.parentIn' D.memO D.sortc kv] at pre
    rw [kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv, pre]
    by_cases r : ∃ e f, Records C.edge (C.jungle.Anc k) k f e
    · rw [if_pos r, if_pos (hr.mpr r), if_neg (fun h => by cases h.2)]
    · rw [if_neg r, if_neg (fun h => r (hr.mp h))]
      by_cases b : ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w
      · rw [if_pos b, if_pos (hb.mpr b), if_neg (fun h => by cases h.2)]
      · rw [if_neg b, if_neg (fun h => b (hb.mp h)), if_neg nx, if_pos sk, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg (fun h => kx h.1), h3 k kv]
    refine (typ_same_of D kv hr hb ?_).symm
    rw [he k k]
    exact ⟨fun h => h.elim id (fun q => absurd q.1 kx), Or.inl⟩

/-- **Self-loop deletion**: only the type of `x` moves, `SELF` to `NONHEADER`. -/
theorem self_delete_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x x a b) (ex : C.edge x x)
    (s : LState) (hs : Exact C verts O s) :
    Exact C' verts O ⟨s.hdr, selfRetype s.ms x .self .nonheader⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hE : C'.edge = removeEdge C.edge x x := funext fun a => funext fun b => propext (he a b)
  have hE' : C.edge = insertEdge C'.edge x x := by rw [hE, ins_remove_self ex]
  have hrec : ∀ k f e, Records C'.edge (C'.jungle.Anc k) k f e ↔
      Records C.edge (C.jungle.Anc k) k f e := by
    intro k f e; rw [hE', hj]; exact (rec_ins_self _ _ _ _ _ _).symm
  have lb : ∀ k w, LocalBody C'.edge (C'.jungle.Anc k) k w ↔
      LocalBody C.edge (C.jungle.Anc k) k w := by
    intro k w; rw [hE', hj]; exact (lb_ins_self _ _ _ _ _).symm
  refine ⟨h1.trans (hdr_same_of_lb D hj lb), fun k kv e f => (h2 k kv e f).trans (hrec k f e).symm,
    fun k kv => ?_⟩
  have hr : (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) ↔
      ∃ e f, Records C.edge (C.jungle.Anc k) k f e :=
    ⟨fun ⟨e, f, r⟩ => ⟨e, f, (hrec k f e).mp r⟩, fun ⟨e, f, r⟩ => ⟨e, f, (hrec k f e).mpr r⟩⟩
  have hb : (∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w) ↔
      ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w :=
    ⟨fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mp l⟩, fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mpr l⟩⟩
  show (if k = x ∧ s.ms.typ x = .self then .nonheader else s.ms.typ k) = _
  by_cases kx : k = x
  · subst kx
    have sk : ¬ C'.edge k k := fun h => ((he k k).mp h).2 ⟨rfl, rfl⟩
    have pre := h3 k kv
    rw [kk_typ_char C verts D.edgeIn' D.parentIn' D.memO D.sortc kv] at pre
    rw [kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv, pre]
    by_cases r : ∃ e f, Records C.edge (C.jungle.Anc k) k f e
    · rw [if_pos r, if_pos (hr.mpr r), if_neg (fun h => by cases h.2)]
    · rw [if_neg r, if_neg (fun h => r (hr.mp h))]
      by_cases b : ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w
      · rw [if_pos b, if_pos (hb.mpr b), if_neg (fun h => by cases h.2)]
      · rw [if_neg b, if_neg (fun h => b (hb.mp h)), if_pos ex, if_neg sk, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg (fun h => kx h.1), h3 k kv]
    refine (typ_same_of D kv hr hb ?_).symm
    rw [he k k]
    exact ⟨fun h => h.1, fun h => ⟨h, fun q => kx q.1⟩⟩

/-! ### Forward edges -/

/-- **Forward-edge insertion** (`x` a proper ancestor of `y`): headers stay, and the walk
`propagateIrreducible(H[y], y, x)` leaves records and types exact. -/
theorem fwd_insert_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (fwd : C.jungle.Anc x y) (xy : x ≠ y)
    (yv : y ∈ verts) (s : LState) (hs : Exact C verts O s) (n : Nat)
    (hn : prk C.jungle verts y ≤ n) :
    Exact C' verts O
      ⟨s.hdr, (propagate (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms).2⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hE : C'.edge = insertEdge C.edge x y := funext fun a => funext fun b => propext (he a b)
  have S := fwdSetup_of_exact C verts D.edgeIn' D.parentIn' D.memO D.sortc fwd yv s.ms h2 h3
  have R := propagate_forward_exact S _ (fun a b => ofConfiguration_anc C verts a b) (prk C.jungle verts)
    (fun v p e => prk_lt C.jungle verts ((D.memO p).mp (S.hdrAnc v p e).2.2.1) (S.hdrAnc v p e).2.2.2) n hn
  have lb : ∀ k w, LocalBody C'.edge (C'.jungle.Anc k) k w ↔
      LocalBody C.edge (C.jungle.Anc k) k w := by
    intro k w; rw [hE, hj]; exact (forward_insert_exact C x y k fwd).1 w
  have hrec : ∀ k f e, Records C'.edge (C'.jungle.Anc k) k f e ↔
      Records (insertEdge C.edge x y) (C.jungle.Anc k) k f e := by
    intro k f e; rw [hE, hj]
  rw [h1]
  refine ⟨hdr_same_of_lb D hj lb, fun k kv e f => ((R k ((D.memO k).mpr kv)).1 e f).trans
    (hrec k f e).symm, fun k kv => ?_⟩
  obtain ⟨_, ri, rt⟩ := R k ((D.memO k).mpr kv)
  by_cases irr : (propagate (Flow.ofConfiguration C verts).anc (KK C verts O).hdr y x n
      ((KK C verts O).hdr y) s.ms).2.typ k = .irreducible
  · rw [irr, kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv]
    obtain ⟨e, f, r⟩ := ri.mp irr
    rw [if_pos ⟨e, f, (hrec k f e).mpr r⟩]
  · rw [rt irr, h3 k kv]
    have no' : ¬ ∃ e f, Records C'.edge (C'.jungle.Anc k) k f e :=
      fun ⟨e, f, r⟩ => irr (ri.mpr ⟨e, f, (hrec k f e).mp r⟩)
    have no : ¬ ∃ e f, Records C.edge (C.jungle.Anc k) k f e :=
      fun ⟨e, f, r⟩ => no' ⟨e, f, (hrec k f e).mpr (records_insert_mono r)⟩
    refine (typ_same_of D kv ⟨fun h => absurd h no', fun h => absurd h no⟩
      ⟨fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mp l⟩, fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mpr l⟩⟩ ?_).symm
    rw [he k k]
    exact ⟨fun h => h.elim id (fun q => absurd (q.1.symm.trans q.2) xy), Or.inl⟩

/-- **Forward-edge deletion** (a non-tree edge, `x` a proper ancestor of `y`): headers stay, and the
walk `unpropagateIrreducible(H[y], y, x, false)` leaves records and types exact. -/
theorem fwd_delete_case (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b) (fwd : C.jungle.Anc x y) (xy : x ≠ y)
    (nontree : C.jungle.parent y ≠ some x) (ex : C.edge x y)
    (yv : y ∈ verts) (s : LState) (hs : Exact C verts O s) (n : Nat)
    (hn : prk C.jungle verts y ≤ n) :
    Exact C' verts O ⟨s.hdr, unpropagate s.hdr y x n (s.hdr y) s.ms⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hE : C'.edge = removeEdge C.edge x y := funext fun a => funext fun b => propext (he a b)
  have S := fwdSetup_of_exact C verts D.edgeIn' D.parentIn' D.memO D.sortc fwd yv s.ms h2 h3
  have R := unpropagate_forward_exact S nontree ex (prk C.jungle verts)
    (fun v p e => prk_lt C.jungle verts ((D.memO p).mp (S.hdrAnc v p e).2.2.1) (S.hdrAnc v p e).2.2.2) n hn
  have lb : ∀ k w, LocalBody C'.edge (C'.jungle.Anc k) k w ↔
      LocalBody C.edge (C.jungle.Anc k) k w := by
    intro k w; rw [hE, hj]; exact (forward_delete_exact C x y k fwd nontree).1 w
  have hrec : ∀ k f e, Records C'.edge (C'.jungle.Anc k) k f e ↔
      Records (removeEdge C.edge x y) (C.jungle.Anc k) k f e := by
    intro k f e; rw [hE, hj]
  rw [h1]
  refine ⟨hdr_same_of_lb D hj lb, fun k kv e f => ((R k ((D.memO k).mpr kv)).1 e f).trans
    (hrec k f e).symm, fun k kv => ?_⟩
  obtain ⟨_, ri, rt⟩ := R k ((D.memO k).mpr kv)
  have hb : (∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w) ↔
      ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w :=
    ⟨fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mp l⟩, fun ⟨w, a, l⟩ => ⟨w, a, (lb k w).mpr l⟩⟩
  have hs' : C'.edge k k ↔ C.edge k k := by
    rw [he k k]
    exact ⟨fun h => h.1, fun h => ⟨h, fun q => xy (q.1.symm.trans q.2)⟩⟩
  by_cases irr : (unpropagate (KK C verts O).hdr y x n ((KK C verts O).hdr y) s.ms).typ k =
      .irreducible
  · rw [irr, kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv]
    obtain ⟨e, f, r⟩ := ri.mp irr
    rw [if_pos ⟨e, f, (hrec k f e).mpr r⟩]
  · have no' : ¬ ∃ e f, Records C'.edge (C'.jungle.Anc k) k f e :=
      fun ⟨e, f, r⟩ => irr (ri.mpr ⟨e, f, (hrec k f e).mp r⟩)
    rcases rt irr with ⟨pni, eq⟩ | ⟨pi, eq⟩
    · rw [eq, h3 k kv]
      have no : ¬ ∃ e f, Records C.edge (C.jungle.Anc k) k f e := by
        rintro ⟨e, f, r⟩
        rw [h3 k kv, kk_typ_char C verts D.edgeIn' D.parentIn' D.memO D.sortc kv,
          if_pos ⟨e, f, r⟩] at pni
        exact pni rfl
      exact (typ_same_of D kv ⟨fun h => absurd h no', fun h => absurd h no⟩ hb hs').symm
    · rw [eq, kk_typ_char C' verts D.edgeIn D.parentIn D.memO D.sort kv, if_neg no']
      -- a pre-state irreducible stage has a body member besides its head
      have hr0 : ∃ e f, Records C.edge (C.jungle.Anc k) k f e := by
        rw [h3 k kv, kk_typ_char C verts D.edgeIn' D.parentIn' D.memO D.sortc kv] at pi
        refine Classical.byContradiction fun nr => ?_
        rw [if_neg nr] at pi
        by_cases b : ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w
        · rw [if_pos b] at pi; cases pi
        · rw [if_neg b] at pi
          by_cases sk : C.edge k k
          · rw [if_pos sk] at pi; cases pi
          · rw [if_neg sk] at pi; cases pi
      obtain ⟨e, f, r⟩ := hr0
      rw [if_pos (hb.mpr ⟨e, r.2.1, r.1⟩)]

end

end LNF.Irreducible
