module
public import TerminalFanDecomposition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem word_relation_fresh_end_acyclic {xs : List V} (nodup : xs.Nodup)
    (z : V) (fresh : z ∉ xs) : Acyclic (wordRelation xs z) := by
  induction xs with
  | nil => exact fun _ _ edge _ => edge
  | cons x rest ih =>
      obtain ⟨headFresh, tailNodup⟩ := List.nodup_cons.mp nodup
      have zFresh : z ∉ rest := fun member => fresh (List.mem_cons_of_mem x member)
      have noIncoming : ∀ v, ¬ wordRelation (x :: rest) z v x := by
        intro v edge
        have member := word_relation_target_mem edge
        rcases List.mem_append.mp member with old | last
        · exact headFresh old
        · exact fresh (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp last).symm))
      apply acyclic_add_source noIncoming
      have restrict : ∀ p q, deleteVertex (wordRelation (x :: rest) z) x p q → wordRelation rest z p q := by
        intro p q edge
        rcases edge.2.2 with head | tail
        · exact False.elim (edge.1 head.1)
        · exact tail
      exact fun p q edge back => ih tailNodup zFresh p q (restrict p q edge) (reach_mono restrict back)

theorem word_relation_member_to_end {xs : List V} {z v : V} (member : v ∈ xs ++ [z]) :
    Reach (wordRelation xs z) v z := by
  induction xs with
  | nil =>
      have same := List.mem_singleton.mp member
      subst v
      exact .refl
  | cons x rest ih =>
      rcases List.mem_cons.mp member with atHead | tail
      · subst v
        exact walk_to_reach (word_relation_walk x rest z)
      · exact reach_mono (fun _ _ edge => Or.inr edge) (ih tail)

theorem fan_relation_strong (vertices : FiniteListing V) {xs : List V} {z : V}
    (order : (xs ++ [z]).Perm vertices.elements) : Strong (fanRelation xs z) := by
  have toHub : ∀ v, Reach (fanRelation xs z) (some v) none := by
    intro v
    have suffix := word_relation_member_to_end (order.mem_iff.mpr (vertices.complete v))
    exact Reach.tail (reach_map some (fun _ _ edge => edge) suffix) rfl
  intro p q
  cases p with
  | none =>
      cases q with
      | none => exact .refl
      | some q => exact reach_edge True.intro
  | some p =>
      cases q with
      | none => exact toHub p
      | some q => exact reach_trans (toHub p) (reach_edge True.intro)

theorem fan_relation_loopless {xs : List V} {z : V} (nodup : (xs ++ [z]).Nodup) :
    Loopless (fanRelation xs z) := by
  have oldNoLoops := word_relation_fresh_end_loopless (List.nodup_append.mp nodup).1 z
    (fun member => (List.nodup_append.mp nodup).2.2 z member z (by simp) rfl)
  intro v
  cases v with
  | none => exact False.elim
  | some v => exact oldNoLoops v

theorem fan_relation_nonhub_outgoing {xs : List V} {z : V} (nodup : (xs ++ [z]).Nodup) :
    ∀ p q r, fanRelation xs z (some p) q → fanRelation xs z (some p) r → q = r := by
  have fresh : z ∉ xs := fun member => (List.nodup_append.mp nodup).2.2 z member z (by simp) rfl
  intro p q r first second
  cases q with
  | none =>
      cases r with
      | none => rfl
      | some r => exact False.elim (fresh (first ▸ word_relation_source_mem second))
  | some q =>
      cases r with
      | none => exact False.elim (fresh (second ▸ word_relation_source_mem first))
      | some r => exact congrArg some (word_relation_outgoing_unique (List.nodup_append.mp nodup).1 first second)

theorem fan_relation_every_header (vertices : FiniteListing V) {xs : List V} {z : V}
    (order : (xs ++ [z]).Perm vertices.elements) : ∀ root, T1T2Collapse (fanRelation xs z) root := by
  have nodup := order.symm.nodup vertices.nodup
  have fresh : z ∉ xs := fun member => (List.nodup_append.mp nodup).2.2 z member z (by simp) rfl
  apply (flat_sem_iff (optionVertexListing vertices).elements (optionVertexListing vertices).complete
    (fan_relation_strong vertices order)
    (hub_root_deleted_acyclic (word_relation_fresh_end_acyclic (List.nodup_append.mp nodup).1 z fresh)
      (fun _ => True) (fun v => v = z))).mpr
  intro x different p d q e pCone _ qCone _ first second
  cases x with
  | none => exact False.elim (different rfl)
  | some x =>
      have pSame := hub_all_shoot_cone_singleton (fun _ => True.intro) pCone
      have qSame := hub_all_shoot_cone_singleton (fun _ => True.intro) qCone
      exact fan_relation_nonhub_outgoing nodup x d e (pSame ▸ first) (qSame ▸ second)

theorem fan_relation_terminal (vertices : FiniteListing V) {xs : List V} {z : V}
    (order : (xs ++ [z]).Perm vertices.elements) :
    TwoRootTerminal (fanRelation xs z) none (some (xs.headD z)) := by
  have everywhere := fan_relation_every_header vertices order
  refine ⟨by simp, fan_relation_loopless (order.symm.nodup vertices.nodup),
    fan_relation_strong vertices order, everywhere none, everywhere _, ?_⟩
  intro v notFirst notSecond
  cases v with
  | none => exact False.elim (notFirst rfl)
  | some v =>
      have away : v ≠ xs.headD z := fun same => notSecond (congrArg some same)
      have oldFlow : Reach (wordRelation xs z) (xs.headD z) v := by
        cases shape : xs with
        | nil =>
            have member := order.mem_iff.mpr (vertices.complete v)
            have same : v = z := by
              simpa only [shape, List.nil_append, List.mem_singleton] using member
            subst v
            exact .refl
        | cons b tail =>
            have walk := word_relation_walk b tail z
            have member : v ∈ (b :: tail) ++ [z] := by
              simpa only [shape] using order.mem_iff.mpr (vertices.complete v)
            obtain ⟨_, _, initialWalk, _, _⟩ := walk_split walk member
            simpa only [List.headD_cons] using walk_to_reach initialWalk
      obtain ⟨word, walk⟩ := reach_has_walk oldFlow
      rcases walk_incoming_edge (x := v) walk (by simp) with atStart | incoming
      · exact False.elim (away atStart)
      · obtain ⟨p, _, edge⟩ := incoming
        exact ⟨none, some p, True.intro, edge, by simp⟩

theorem flat_terminal_fan_converse (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (shape : FlatTerminalFan vertices E a b) :
    TwoRootTerminal E a b ∧ Acyclic (deleteVertex E a) := by
  obtain ⟨away, z, xs, path, order, edges⟩ := shape
  let iso : GraphIso E (fanRelation xs z) :=
    ⟨(splitRootLabels a).forward, (splitRootLabels a).backward,
      (splitRootLabels a).left_inverse, (splitRootLabels a).right_inverse, edges⟩
  have head : xs.headD z = (⟨b, away⟩ : RootComplement a) :=
    (walk_start_headD (path_to_walk path)).symm
  have constructed := fan_relation_terminal (subtypeListing vertices (fun v => v ≠ a)) order
  have terminal := graph_iso_two_root_terminal vertices iso.symm constructed
  have nodup := order.symm.nodup (subtypeListing vertices (fun v => v ≠ a)).nodup
  have fresh : z ∉ xs := fun member => (List.nodup_append.mp nodup).2.2 z member z (by simp) rfl
  have acyclic := hub_root_deleted_acyclic
    (word_relation_fresh_end_acyclic (List.nodup_append.mp nodup).1 z fresh)
    (fun _ => True) (fun v => v = z)
  have root : iso.forward a = none := split_root_at_mark a
  have originalFlat := graph_iso_acyclic (iso.deleted a).symm
    (show Acyclic (deleteVertex (fanRelation xs z) (iso.forward a)) from root.symm ▸ acyclic)
  refine ⟨?_, originalFlat⟩
  change TwoRootTerminal E a ((splitRootLabels a).backward (some (xs.headD z))) at terminal
  simpa only [head, splitRootLabels, splitRootBackward] using terminal

theorem flat_terminal_fan_iff (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) :
    FlatTerminalFan vertices E a b ↔ TwoRootTerminal E a b ∧ Acyclic (deleteVertex E a) :=
  ⟨flat_terminal_fan_converse vertices, fun pair => two_root_terminal_flat_shape vertices pair.1 pair.2⟩

end ReducibleFlow.Formal

