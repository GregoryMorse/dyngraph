module

public import LNF.Reducible.RepairLemma

public section

/-! L14 (paper claim `red:prop:local`, clause (ii), tree-edge updates): the sharp locality of the
re-hang repair.

`insertion_repair_lemma`/`deletion_repair_lemma` say that every vertex `h` outside the candidate set
`K = repairCandidates` (the moved region, the affected set of Algorithm `rehang`, and the
reattachment candidates, `repairCandidates_mem`) keeps its loop type and its loop body.  Here the
immediate headers are pinned down: a vertex whose immediate header changed has a candidate header
among its old or new header ancestors, i.e. it is a member of a loop headed on `K` (the loops whose
headers lie on the moved vertices' header chains and on the reattachment chains), and every vertex
outside `K` keeps its type.  The argument is purely about the two header functions: the new one is strict
(`DominanceNested.intervals`), and unchanged bodies off `K` leave no room for two different immediate
headers outside `K`. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem transitiveMembers_inv {H : V → Option V} {h v : V} (m : TransitiveMembers H h v) :
    ∃ p, H v = some p ∧ (h = p ∨ TransitiveMembers H h p) := by
  cases m with
  | direct e => exact ⟨h, e, Or.inl rfl⟩
  | @inner u _ prev e => exact ⟨u, e, Or.inr prev⟩

/-- Header functions with the same bodies off `K` have the same immediate header at every vertex that
has no `K`-header among its old or new header ancestors. -/
theorem header_eq_off_candidates (H H' : V → Option V) (rk : V → Nat)
    (sH' : ∀ h v, TransitiveMembers H' h v → rk h < rk v) (K : V → Prop)
    (U : ∀ h, ¬ K h → ∀ v, TransitiveMembers H' h v ↔ TransitiveMembers H h v) (v : V)
    (noK : ∀ h, K h → ¬ TransitiveMembers H h v ∧ ¬ TransitiveMembers H' h v) : H' v = H v := by
  have oldNK : ∀ p, H v = some p → ¬ K p := fun p e kp =>
    (noK p kp).1 (TransitiveMembers.direct e)
  have newNK : ∀ p, H' v = some p → ¬ K p := fun p e kp =>
    (noK p kp).2 (TransitiveMembers.direct e)
  cases e : H v with
  | none =>
    cases e' : H' v with
    | none => rfl
    | some p' =>
      have a := (U p' (newNK p' e') v).mp (TransitiveMembers.direct e')
      obtain ⟨q, hq, _⟩ := transitiveMembers_inv a
      rw [e] at hq
      exact absurd hq (by simp)
  | some p =>
    cases e' : H' v with
    | none =>
      have a := (U p (oldNK p e) v).mpr (TransitiveMembers.direct e)
      obtain ⟨q, hq, _⟩ := transitiveMembers_inv a
      rw [e'] at hq
      exact absurd hq (by simp)
    | some p' =>
      by_cases same : p' = p
      · rw [same]
      · exfalso
        have a := (U p' (newNK p' e') v).mp (TransitiveMembers.direct e')
        have b := (U p (oldNK p e) v).mpr (TransitiveMembers.direct e)
        obtain ⟨q, hq, ha⟩ := transitiveMembers_inv a
        obtain ⟨r, hr, hb⟩ := transitiveMembers_inv b
        rw [e] at hq
        rw [e'] at hr
        have hq' : q = p := Option.some.inj hq.symm
        have hr' : r = p' := Option.some.inj hr.symm
        rw [hq'] at ha
        rw [hr'] at hb
        rcases ha with ha | ha
        · exact same ha
        · rcases hb with hb | hb
          · exact same hb.symm
          · have ha' := (U p' (newNK p' e') _).mpr ha
            have x := sH' _ _ ha'
            have y := sH' _ _ hb
            omega

variable [DecidableEq V]

/-- **Tree-edge insertion locality.**  After an accepted adopting insertion, a vertex outside the
candidate set keeps its type, and a vertex whose immediate header changed has a candidate among its
old or new header ancestors. -/
theorem insertion_tree_locality (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) (result)
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = some result) :
    let K := repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved
    let N := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    (∀ h, h ∉ K → N.types h = state.types h) ∧
      ∀ v, N.headers v ≠ state.headers v →
        ∃ h, h ∈ K ∧ (TransitiveMembers state.headers h v ∨ TransitiveMembers N.headers h v) := by
  intro K N
  obtain ⟨_, _, frame⟩ := insertion_repair_lemma old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target adopted subtree parents single
  obtain ⟨unchanged, post⟩ := frame result success
  obtain ⟨oracle, _, dn, _⟩ := post hu
  refine ⟨fun h hk => (unchanged h hk).1, fun v changed => ?_⟩
  refine Classical.byContradiction fun none => ?_
  have noK : ∀ h, h ∈ K → ¬ TransitiveMembers state.headers h v ∧ ¬ TransitiveMembers N.headers h v := by
    intro h hk
    constructor
    · intro m; exact none ⟨h, hk, Or.inl m⟩
    · intro m; exact none ⟨h, hk, Or.inr m⟩
  exact changed (header_eq_off_candidates state.headers N.headers (fun w => current.jungle.pre (some w))
    (fun h v m => (dn.intervals h v m).1)
    (fun h => h ∈ K) (fun h hk v => (unchanged h hk).2 v) v noK)

/-- **Tree-edge deletion locality** (as `insertion_tree_locality`; a deletion repair needs no
reducibility hypothesis). -/
theorem deletion_tree_locality (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (oldTree : old.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ old.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (result)
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inl ⟨target, subtree⟩) parents = some result) :
    let K := repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved
    let N := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    (∀ h, h ∉ K → N.types h = state.types h) ∧
      ∀ v, N.headers v ≠ state.headers v →
        ∃ h, h ∈ K ∧ (TransitiveMembers state.headers h v ∨ TransitiveMembers N.headers h v) := by
  intro K N
  obtain ⟨_, frame⟩ := deletion_repair_lemma old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target oldTree subtree parents single
  obtain ⟨unchanged, oracle, _, dn, _⟩ := frame result success
  refine ⟨fun h hk => (unchanged h hk).1, fun v changed => ?_⟩
  refine Classical.byContradiction fun none => ?_
  have noK : ∀ h, h ∈ K → ¬ TransitiveMembers state.headers h v ∧ ¬ TransitiveMembers N.headers h v := by
    intro h hk
    constructor
    · intro m; exact none ⟨h, hk, Or.inl m⟩
    · intro m; exact none ⟨h, hk, Or.inr m⟩
  exact changed (header_eq_off_candidates state.headers N.headers (fun w => current.jungle.pre (some w))
    (fun h v m => (dn.intervals h v m).1)
    (fun h => h ∈ K) (fun h hk v => (unchanged h hk).2 v) v noK)

end LNF.Reducible
