module

public import LNF.Irreducible.CollapseHeaders
public import LNF.Irreducible.NJungle

public section

/-! Bridge from the repository's `Configuration`/`Jungle` to the marking-collapse `Flow`:
the well-formedness assumptions of `CollapseStages` hold for every configuration whose vertex
list contains the edges and tree parents, and the stage body identity is stated for the
repository's `LocalBody` (backward reachability inside `T(h)`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal

open Classical in
/-- The collapse flow of a configuration over vertices `verts`. -/
@[expose] noncomputable def Flow.ofConfiguration (C : NConf Nat) (verts : List Nat) : Flow where
  verts := verts
  edge := fun a b => decide (C.edge a b)
  pre := fun v => C.jungle.pre (some v)
  post := fun v => C.jungle.post (some v)
  parent := fun v => C.jungle.parent v

theorem ofConfiguration_anc (C : NConf Nat) (verts : List Nat) (a b : Nat) :
    (Flow.ofConfiguration C verts).anc a b = true ↔ C.jungle.Anc a b := by
  unfold Flow.anc Flow.ofConfiguration
  simp only [decide_eq_true_eq]
  exact (ancestor_iff_interval' C.jungle a b).symm

theorem ofConfiguration_edge (C : NConf Nat) (verts : List Nat) (a b : Nat) :
    (Flow.ofConfiguration C verts).edge a b = true ↔ C.edge a b := by
  unfold Flow.ofConfiguration
  simp

theorem ofConfiguration_good (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) :
    (Flow.ofConfiguration C verts).Good where
  preInj := by
    intro u _ v _ e
    have := C.jungle.pre_injective _ _ e
    exact Option.some.inj this
  postInj := by
    intro u _ v _ e
    have := C.jungle.post_injective _ _ e
    exact Option.some.inj this
  valid := fun v _ => C.jungle.interval_valid (some v)
  laminar := by
    intro u _ v _
    rcases C.jungle.interval_laminar (some u) (some v) with a | a | a | a
    · left; exact decide_eq_true a
    · right; left; exact decide_eq_true a
    · right; right; left; simpa [Flow.ofConfiguration] using a
    · right; right; right; simpa [Flow.ofConfiguration] using a
  edgeVerts := by
    intro a b e
    exact edgeIn a b ((ofConfiguration_edge C verts a b).mp e)
  treeEdge := by
    intro x hx y hy hne a
    have anc := (ofConfiguration_anc C verts x y).mp a
    cases anc with
    | refl => exact absurd rfl hne
    | @tail p _ hp e =>
      refine ⟨p, parentIn y p hy e, (ofConfiguration_edge C verts p y).mpr
        (C.real_tree_edges p y e), (ofConfiguration_anc C verts x p).mpr hp, ?_⟩
      have := C.jungle.parent_strict y
      rw [e] at this
      exact this

theorem ReachIn.anc_src' {G : Flow} {h a c : Nat} (p : ReachIn G h a c) : G.anc h a = true := by
  cases p <;> assumption

/-- `ReachIn` is backward reachability inside `T(h)` in the repository's vocabulary. -/
theorem reachIn_iff (C : NConf Nat) (verts : List Nat) (h a c : Nat) :
    ReachIn (Flow.ofConfiguration C verts) h a c ↔
      (C.jungle.Anc h a ∧ Reach (inside C.edge (C.jungle.Anc h)) a c) := by
  constructor
  · intro p
    have hs : C.jungle.Anc h a := (ofConfiguration_anc C verts h a).mp p.anc_src'
    refine ⟨hs, ?_⟩
    induction p with
    | refl _ => exact Reach.refl
    | @step a b c ha e rest ih =>
      have hb : C.jungle.Anc h b := (ofConfiguration_anc C verts h b).mp rest.anc_src'
      exact reach_trans (Reach.tail Reach.refl
        ⟨(ofConfiguration_anc C verts h a).mp ha, hb, (ofConfiguration_edge C verts a b).mp e⟩)
        (ih hb)
  · rintro ⟨hs, r⟩
    induction r with
    | refl => exact ReachIn.refl ((ofConfiguration_anc C verts h a).mpr hs)
    | @tail b d _ e ih =>
      exact ih.trans (ReachIn.step ((ofConfiguration_anc C verts h b).mpr e.1)
        ((ofConfiguration_edge C verts b d).mpr e.2.2)
        (ReachIn.refl ((ofConfiguration_anc C verts h d).mpr e.2.1)))

/-- Body identity (`lem:body`, stage form) for a configuration: when `h` is processed in
reverse preorder, its group is exactly the repository's `LocalBody` of `h` -- the vertices of
`T(h)` that reach `h` inside `T(h)`. -/
theorem body_identity_configuration (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O done R' : List Nat} {h : Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (eq : O = done ++ h :: R') :
    ∀ u ∈ O, ((step (Flow.ofConfiguration C verts)
        (done.foldl (step (Flow.ofConfiguration C verts)) CState.init) h).rho u = h ↔
      LNF.LocalBody C.edge (C.jungle.Anc h) h u) := by
  intro u hu
  have good := ofConfiguration_good C verts edgeIn parentIn
  rw [stage_body_identity (G := Flow.ofConfiguration C verts) good memO sort eq u hu,
    ofConfiguration_anc, reachIn_iff]
  exact ⟨fun ⟨a, _, r⟩ => ⟨a, r⟩, fun ⟨a, r⟩ => ⟨a, a, r⟩⟩

theorem localBody_iff (C : NConf Nat) (verts : List Nat) (h u : Nat) :
    (((Flow.ofConfiguration C verts).anc h u = true ∧
      ReachIn (Flow.ofConfiguration C verts) h u h)) ↔
      LNF.LocalBody C.edge (C.jungle.Anc h) h u := by
  rw [ofConfiguration_anc, reachIn_iff]
  exact ⟨fun ⟨a, _, r⟩ => ⟨a, r⟩, fun ⟨a, r⟩ => ⟨a, a, r⟩⟩

/-- Transitive-body identity for a configuration (`lem:body`): after the whole collapse,
`{h} ∪ TB(h)` -- the vertices whose header chain reaches `h` -- is exactly `LocalBody` of `h`. -/
theorem transitive_body_configuration (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {h u : Nat} (hh : h ∈ O) (uu : u ∈ O) :
    Chain (collapse (Flow.ofConfiguration C verts) O) u h ↔
      LNF.LocalBody C.edge (C.jungle.Anc h) h u := by
  rw [← localBody_iff C verts]
  exact transitive_body_identity (G := Flow.ofConfiguration C verts)
    (ofConfiguration_good C verts edgeIn parentIn) memO sort hh uu

/-- Record identity for a configuration (`lem:recid`). -/
theorem record_identity_configuration (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g w u : Nat} (gO : g ∈ O) (uO : u ∈ O) :
    (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent g ↔
      (u ≠ g ∧ LNF.LocalBody C.edge (C.jungle.Anc g) g u ∧ C.edge w u ∧ ¬ C.jungle.Anc g w) := by
  have good := ofConfiguration_good C verts edgeIn parentIn
  rw [record_identity (G := Flow.ofConfiguration C verts) good memO sort gO uO,
    transitive_body_configuration C verts edgeIn parentIn memO sort gO uO,
    ofConfiguration_edge]
  have : (Flow.ofConfiguration C verts).anc g w = false ↔ ¬ C.jungle.Anc g w := by
    rw [← ofConfiguration_anc C verts]; simp
  rw [this]

/-- Type claim of `lem:recid` for a configuration. -/
theorem irreducible_iff_configuration (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O done R' : List Nat} {h : Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (eq : O = done ++ h :: R') :
    (collapse (Flow.ofConfiguration C verts) O).typ h = .irreducible ↔
      ∃ u, u ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h u ∧
        ∃ w, C.edge w u ∧ ¬ C.jungle.Anc h w := by
  have good := ofConfiguration_good C verts edgeIn parentIn
  have hO : h ∈ O := by rw [eq]; simp
  rw [irreducible_iff_outside_predecessor (G := Flow.ofConfiguration C verts) good memO sort eq]
  constructor
  · rintro ⟨u, une, ch, w, e, anf⟩
    have uO : u ∈ O := (memO u).mpr (good.edgeVerts w u e).2
    refine ⟨u, une, ?_, w, (ofConfiguration_edge C verts w u).mp e, ?_⟩
    · exact (transitive_body_configuration C verts edgeIn parentIn memO sort hO uO).mp ch
    · rw [← ofConfiguration_anc C verts]; simpa using anf
  · rintro ⟨u, une, lb, w, e, anf⟩
    have uO : u ∈ O := (memO u).mpr (edgeIn w u e).2
    refine ⟨u, une, ?_, w, (ofConfiguration_edge C verts w u).mpr e, ?_⟩
    · exact (transitive_body_configuration C verts edgeIn parentIn memO sort hO uO).mpr lb
    · rw [← ofConfiguration_anc C verts] at anf; simpa using anf

/-- Record identity (`lem:recid`) in the paper's vocabulary: `u` is a transitive member of `g`
other than `g` (its header chain reaches `g`) and `w` is a predecessor of `u` outside `T(g)`. -/
theorem record_identity_chain (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g w u : Nat} (gO : g ∈ O) (uO : u ∈ O) :
    (w, u) ∈ (collapse (Flow.ofConfiguration C verts) O).ent g ↔
      (u ≠ g ∧ Chain (collapse (Flow.ofConfiguration C verts) O) u g ∧ C.edge w u ∧
        ¬ C.jungle.Anc g w) := by
  rw [record_identity_configuration C verts edgeIn parentIn memO sort gO uO,
    transitive_body_configuration C verts edgeIn parentIn memO sort gO uO]

/-- Header criterion of `lem:body` for a configuration. -/
theorem header_iff_configuration (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O done R' : List Nat} {h : Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (eq : O = done ++ h :: R') :
    ((collapse (Flow.ofConfiguration C verts) O).typ h = .reducible ∨
      (collapse (Flow.ofConfiguration C verts) O).typ h = .irreducible) ↔
      ∃ u, u ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h u := by
  rw [header_typ_iff (G := Flow.ofConfiguration C verts)
    (ofConfiguration_good C verts edgeIn parentIn) memO sort eq]
  constructor
  · rintro ⟨u, une, a, r⟩
    exact ⟨u, une, (localBody_iff C verts h u).mp ⟨a, r⟩⟩
  · rintro ⟨u, une, lb⟩
    exact ⟨u, une, (localBody_iff C verts h u).mpr lb⟩

/-- Body identity (`lem:body`) for a configuration: (i) `h` is a header of the construction
iff some vertex other than `h` reaches `h` inside `T(h)`, and (ii) the transitive body satisfies
`{h} ∪ TB(h) = R_h(G)`, i.e. `u` reaches `h` through headers iff `u ∈ LocalBody`. -/
theorem body_identity (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O done R' : List Nat} {h : Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (eq : O = done ++ h :: R') :
    (((collapse (Flow.ofConfiguration C verts) O).typ h = .reducible ∨
      (collapse (Flow.ofConfiguration C verts) O).typ h = .irreducible) ↔
      ∃ u, u ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h u) ∧
    ∀ u ∈ O, (Chain (collapse (Flow.ofConfiguration C verts) O) u h ↔
      LNF.LocalBody C.edge (C.jungle.Anc h) h u) := by
  have hO : h ∈ O := by rw [eq]; simp
  exact ⟨header_iff_configuration C verts edgeIn parentIn memO sort eq,
    fun u uO => transitive_body_configuration C verts edgeIn parentIn memO sort hO uO⟩

/-- Header characterization (`lem:body`, header clause), in graph terms: a non-trivial local
return set exists iff there is a non-self back edge into `h`, and that holds iff the seed set
`S_h` of the construction is non-empty iff the collapse body is non-empty; a SELF header is the
separate case of no seed and a self edge. -/
theorem body_header_characterization (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O done R' : List Nat} {h : Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (eq : O = done ++ h :: R') :
    let G := Flow.ofConfiguration C verts
    let st := done.foldl (step G) CState.init
    ((∃ u, u ≠ h ∧ LNF.LocalBody C.edge (C.jungle.Anc h) h u) ↔
        ∃ v, C.edge v h ∧ v ≠ h ∧ C.jungle.Anc h v) ∧
      ((∃ v, C.edge v h ∧ v ≠ h ∧ C.jungle.Anc h v) ↔ seeds G st h ≠ []) ∧
      (seeds G st h ≠ [] ↔ ∃ g, g ∈ bodyOf (closure G st h)) ∧
      ((step G st h).typ h = .self ↔ seeds G st h = [] ∧ G.edge h h = true) := by
  intro G st
  have good := ofConfiguration_good C verts edgeIn parentIn
  have c : Ctx G O done h R' := ⟨good, memO, eq, sort⟩
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← eq]; exact stage_init G O
  have S0 := stage_prefix good memO sort done [] (h :: R') CState.init (by simpa using eq) s0
  refine ⟨?_, ?_, ?_, step_typ_self_iff G st h⟩
  · constructor
    · rintro ⟨u, une, lb⟩
      obtain ⟨v, e, vne, av⟩ := (return_iff_back_edge G h).mp
        ⟨u, une, (localBody_iff C verts h u).mpr lb |>.1, (localBody_iff C verts h u).mpr lb |>.2⟩
      exact ⟨v, (ofConfiguration_edge C verts v h).mp e, vne,
        (ofConfiguration_anc C verts h v).mp av⟩
    · rintro ⟨v, e, vne, av⟩
      obtain ⟨u, une, a, r⟩ := (return_iff_back_edge G h).mpr
        ⟨v, (ofConfiguration_edge C verts v h).mpr e, vne,
          (ofConfiguration_anc C verts h v).mpr av⟩
      exact ⟨u, une, (localBody_iff C verts h u).mp ⟨a, r⟩⟩
  · rw [seeds_ne_iff]
    constructor
    · rintro ⟨v, e, vne, av⟩
      have vV : v ∈ verts := (edgeIn v h e).1
      refine ⟨v, vV, ?_⟩
      simp only [G, Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨(ofConfiguration_edge C verts v h).mpr e, vne⟩, (ofConfiguration_anc C verts h v).mpr av⟩
    · rintro ⟨v, _, hb⟩
      simp only [G, Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
      exact ⟨v, (ofConfiguration_edge C verts v h).mp hb.1.1, hb.1.2,
        (ofConfiguration_anc C verts h v).mp hb.2⟩
  · exact (body_exists_iff G st h).symm

/-- Laminarity (`irred:inline:laminarity`) for a configuration: the immediate header of every
vertex is a proper DFS ancestor; transitive member sets stay inside the header's subtree with
strictly nested intervals; any two member sets are disjoint or nested; and no header chain
cycles. -/
theorem laminarity (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O) ∧
    (∀ u h, u ∈ O → Chain K u h → C.jungle.Anc h u ∧
      (u ≠ h → C.jungle.pre (some h) < C.jungle.pre (some u) ∧
        C.jungle.post (some u) < C.jungle.post (some h))) ∧
    (∀ h₁ h₂, (∀ u, Chain K u h₁ → ¬ Chain K u h₂) ∨ (∀ u, Chain K u h₁ → Chain K u h₂) ∨
      (∀ u, Chain K u h₂ → Chain K u h₁)) ∧
    (∀ u h, u ∈ O → Chain K u h → Chain K h u → u = h) := by
  intro K
  obtain ⟨a, b, c, d, e⟩ := collapse_laminar (G := Flow.ofConfiguration C verts)
    (ofConfiguration_good C verts edgeIn parentIn) memO sort
  refine ⟨fun v p hp => ?_, fun u h uO ch => ?_, d, e⟩
  · obtain ⟨x, y, z⟩ := a v p hp
    exact ⟨(ofConfiguration_anc C verts p v).mp x, y, z⟩
  · obtain ⟨x, y⟩ := b u h uO ch
    exact ⟨(ofConfiguration_anc C verts h u).mp x, y⟩

end LNF.Irreducible
