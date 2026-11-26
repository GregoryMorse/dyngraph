module
public import PairedEndpointFixedBijection

@[expose] public section

/-! BOTH quotient inverses identify the full action with LITERAL graph
isomorphisms preserving the two distinguished endpoint roles. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev PairedEndpointIsomorphic {loops : Bool} (first second : PairedEndpointGraph V loops) :=
  ∃ iso : GraphIso first.snd.val second.snd.val,
    iso.forward first.fst.val.fst = second.fst.val.fst ∧ iso.forward first.fst.val.snd = second.fst.val.snd

def pairedEndpointFamilySetoid (V : Type u) (loops : Bool) : Setoid (PairedEndpointGraph V loops) where
  r := PairedEndpointIsomorphic
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.snd.val, rfl, rfl⟩, by
    rintro first second ⟨iso, entry, exit⟩
    refine ⟨iso.symm, ?_, ?_⟩
    · change iso.backward second.fst.val.fst = first.fst.val.fst
      exact (congrArg iso.backward entry).symm.trans (iso.left_inverse _)
    · change iso.backward second.fst.val.snd = first.fst.val.snd
      exact (congrArg iso.backward exit).symm.trans (iso.left_inverse _), by
    rintro first second third ⟨firstIso, firstEntry, firstExit⟩ ⟨secondIso, secondEntry, secondExit⟩
    refine ⟨firstIso.trans secondIso, ?_, ?_⟩
    · change secondIso.forward (firstIso.forward first.fst.val.fst) = third.fst.val.fst
      exact (congrArg secondIso.forward firstEntry).trans secondEntry
    · change secondIso.forward (firstIso.forward first.fst.val.snd) = third.fst.val.snd
      exact (congrArg secondIso.forward firstExit).trans secondExit⟩

theorem paired_endpoint_action_orbit_relation (loops : Bool) (first second : PairedEndpointGraph V loops) :
    (∃ labels, (pairedEndpointGraphAction V loops).act labels first = second) ↔ PairedEndpointIsomorphic first second := by
  constructor
  · rintro ⟨labels, transported⟩
    have endpoints := congrArg (fun data : PairedEndpointGraph V loops => data.fst.val) transported
    have edges := congrArg (fun data : PairedEndpointGraph V loops => data.snd.val) transported
    refine ⟨{
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := ?_ },
      congrArg Prod.fst endpoints, congrArg Prod.snd endpoints⟩
    intro a b
    rw [← edges]
    exact (transportedRelationIso labels first.snd.val).edge_iff a b
  · rintro ⟨iso, entry, exit⟩
    let labels : LabelIso V V := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
    refine ⟨labels, paired_endpoint_graph_ext _ _ (Prod.ext entry exit) ?_⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

def pairedEndpointOrbitClassLabels (V : Type u) (loops : Bool) :
    LabelIso (GroupActionOrbit (pairedEndpointGraphAction V loops)) (Quotient (pairedEndpointFamilySetoid V loops)) where
  forward := Quotient.lift (fun graph => Quotient.mk _ graph) (by
    intro first second related
    exact Quotient.sound ((paired_endpoint_action_orbit_relation loops first second).mp related))
  backward := Quotient.lift (fun graph => groupActionOrbitClass (pairedEndpointGraphAction V loops) graph) (by
    intro first second related
    exact Quotient.sound ((paired_endpoint_action_orbit_relation loops first second).mpr related))
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def pairedEndpointFamilyOrbitListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (Quotient (pairedEndpointFamilySetoid V loops)) :=
  quotientListing (pairedEndpointGraphListing vertices loops) (pairedEndpointFamilySetoid V loops)

theorem paired_endpoint_whole_isomorphism_orbit_count (vertices : FiniteListing V) (loops : Bool) :
    (groupActionOrbitListing (pairedEndpointGraphAction V loops) (pairedEndpointGraphListing vertices loops)).elements.length =
      (pairedEndpointFamilyOrbitListing vertices loops).elements.length :=
  bijection_listing_length _ _ (pairedEndpointOrbitClassLabels V loops).forward
    (pairedEndpointOrbitClassLabels V loops).backward (pairedEndpointOrbitClassLabels V loops).left_inverse
    (pairedEndpointOrbitClassLabels V loops).right_inverse

end ReducibleFlow.Formal

