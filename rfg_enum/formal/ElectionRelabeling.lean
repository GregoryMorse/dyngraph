module
public import SourceComponentRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w} {E : V → V → Prop} {F : W → W → Prop}

def transportHeaderElection (iso : GraphIso E F) (election : HeaderElection E) : HeaderElection F :=
  fun C => ⟨iso.forward (election ((sourceComponentIso iso).backward C)).val, by
    have member := congrArg (graphComponentIso iso).forward
      (election ((sourceComponentIso iso).backward C)).property
    exact member.trans ((graphComponentIso iso).right_inverse C.val)⟩

theorem transport_election_header_at (iso : GraphIso E F) (election : HeaderElection E)
    (C : SourceComponent E) :
    (transportHeaderElection iso election ((sourceComponentIso iso).forward C)).val = iso.forward (election C).val := by
  change iso.forward (election ((sourceComponentIso iso).backward ((sourceComponentIso iso).forward C))).val = _
  rw [(sourceComponentIso iso).left_inverse]

def electionGraphIso (iso : GraphIso E F) (election : HeaderElection E) :
    GraphIso (electionRelation E election) (electionRelation F (transportHeaderElection iso election)) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by
    cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by
    cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)
  edge_iff := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b =>
        change (∃ C, (election C).val = b) ↔ ∃ C, (transportHeaderElection iso election C).val = iso.forward b
        constructor
        · rintro ⟨C, same⟩
          exact ⟨(sourceComponentIso iso).forward C, (transport_election_header_at iso election C).trans
            (congrArg iso.forward same)⟩
        · rintro ⟨C, same⟩
          refine ⟨(sourceComponentIso iso).backward C, ?_⟩
          have projected := congrArg iso.backward same
          change iso.backward (iso.forward (election ((sourceComponentIso iso).backward C)).val) =
            iso.backward (iso.forward b) at projected
          simpa only [iso.left_inverse] using projected
    | some a =>
      cases b with
      | none => exact Iff.rfl
      | some b => exact iso.edge_iff a b

theorem transport_election_collapse_iff (source : FiniteListing V) (target : FiniteListing W)
    (iso : GraphIso E F) (election : HeaderElection E) :
    T1T2Collapse (electionRelation E election) none ↔
      T1T2Collapse (electionRelation F (transportHeaderElection iso election)) none :=
  finite_graph_iso_collapse_iff (optionListing source) (optionListing target)
    (electionGraphIso iso election) none (election_virtual_flow source E election)

theorem graph_iso_some_election_iff (source : FiniteListing V) (target : FiniteListing W)
    (iso : GraphIso E F) : SomeElectionReducible E ↔ SomeElectionReducible F := by
  constructor
  · rintro ⟨election, valid⟩
    exact ⟨transportHeaderElection iso election, (transport_election_collapse_iff source target iso election).mp valid⟩
  · rintro ⟨election, valid⟩
    exact ⟨transportHeaderElection iso.symm election,
      (transport_election_collapse_iff target source iso.symm election).mp valid⟩

theorem graph_iso_every_election_iff (source : FiniteListing V) (target : FiniteListing W)
    (iso : GraphIso E F) : EveryElectionReducible E ↔ EveryElectionReducible F := by
  constructor
  · intro all election
    exact (transport_election_collapse_iff target source iso.symm election).mpr
      (all (transportHeaderElection iso.symm election))
  · intro all election
    exact (transport_election_collapse_iff source target iso election).mpr
      (all (transportHeaderElection iso election))

end ReducibleFlow.Formal

