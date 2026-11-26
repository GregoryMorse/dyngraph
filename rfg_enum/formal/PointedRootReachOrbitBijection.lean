module
public import PointedRootReachOrbitAction

@[expose] public section

/-! BOTH full quotient inverses: graph/variable-entry orbits under all
labels are exactly ordinary rooted-isomorphism classes with a fixed entry. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev EntryReachIsomorphic {loops : Bool} (first second : EntryReachGraph V loops) :=
  ∃ iso : GraphIso first.snd.val second.snd.val, iso.forward first.fst = second.fst

theorem entry_reach_action_orbit_relation (loops : Bool) (first second : EntryReachGraph V loops) :
    (∃ labels, (entryReachGraphAction V loops).act labels first = second) ↔ EntryReachIsomorphic first second := by
  constructor
  · rintro ⟨labels, transported⟩
    have edges := congrArg (fun data : EntryReachGraph V loops => data.snd.val) transported
    refine ⟨{
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := ?_ },
      congrArg Sigma.fst transported⟩
    intro a b
    rw [← edges]
    exact (transportedRelationIso labels first.snd.val).edge_iff a b
  · rintro ⟨iso, roots⟩
    let labels : LabelIso V V := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
    refine ⟨labels, entry_reach_graph_ext _ _ roots ?_⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

noncomputable def entryReachNormalize (h : V) (loops : Bool) (graph : EntryReachGraph V loops) :
    {E : V → V → Prop // sccSourceLoopFamily loops E ∧ Flow E h} :=
  ⟨transportedRelation (swapLabelIso graph.fst h) graph.snd.val, by
    have valid := (entryReachGraphTransport (swapLabelIso graph.fst h) loops graph).snd.property
    change sccSourceLoopFamily loops (transportedRelation (swapLabelIso graph.fst h) graph.snd.val) ∧
      Flow (transportedRelation (swapLabelIso graph.fst h) graph.snd.val) (swapLabels graph.fst h graph.fst) at valid
    rw [swap_labels_first] at valid
    exact valid⟩

theorem entry_reach_normalized_isomorphic (h : V) (loops : Bool) (first second : EntryReachGraph V loops)
    (related : EntryReachIsomorphic first second) :
    RootedIsomorphic h (entryReachNormalize h loops first).val (entryReachNormalize h loops second).val := by
  obtain ⟨iso, roots⟩ := related
  let firstIso := transportedRelationIso (swapLabelIso first.fst h) first.snd.val
  let secondIso := transportedRelationIso (swapLabelIso second.fst h) second.snd.val
  refine ⟨(firstIso.symm.trans iso).trans secondIso, ?_⟩
  change swapLabels second.fst h (iso.forward (swapLabels first.fst h h)) = h
  have back : swapLabels first.fst h h = first.fst :=
    label_iso_backward_root (swapLabelIso first.fst h) (swap_labels_first first.fst h)
  rw [back, roots, swap_labels_first]

noncomputable def entryReachOrbitRootedLabels (h : V) (loops : Bool) :
    LabelIso (GroupActionOrbit (entryReachGraphAction V loops))
      (Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily loops E ∧ Flow E h))) where
  forward := Quotient.lift (fun graph => Quotient.mk _ (entryReachNormalize h loops graph)) (by
    intro first second related
    exact Quotient.sound (entry_reach_normalized_isomorphic h loops first second
      ((entry_reach_action_orbit_relation loops first second).mp related)))
  backward := Quotient.lift (fun graph => groupActionOrbitClass (entryReachGraphAction V loops) ⟨h, graph⟩) (by
    intro first second related
    apply Quotient.sound
    exact (entry_reach_action_orbit_relation loops ⟨h, first⟩ ⟨h, second⟩).mpr related)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      refine (entry_reach_action_orbit_relation loops _ _).mpr ⟨(transportedRelationIso (swapLabelIso graph.fst h) graph.snd.val).symm, ?_⟩
      exact label_iso_backward_root (swapLabelIso graph.fst h) (swap_labels_first graph.fst h)
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      refine ⟨(transportedRelationIso (swapLabelIso h h) graph.val).symm, ?_⟩
      exact label_iso_backward_root (swapLabelIso h h) (swap_labels_first h h)

theorem entry_reach_whole_rooted_orbit_count (vertices : FiniteListing V) (h : V) (loops : Bool) :
    (groupActionOrbitListing (entryReachGraphAction V loops) (entryReachGraphListing vertices loops)).elements.length =
      (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length :=
  bijection_listing_length _ _ (entryReachOrbitRootedLabels h loops).forward (entryReachOrbitRootedLabels h loops).backward
    (entryReachOrbitRootedLabels h loops).left_inverse (entryReachOrbitRootedLabels h loops).right_inverse

end ReducibleFlow.Formal

