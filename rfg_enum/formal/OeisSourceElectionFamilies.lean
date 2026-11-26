module
public import OeisLabeledCfgFamilies
public import ElectionStructure
public import PiCounting
public import PointedPartition

@[expose] public section

/-! The literal published A397965 objects retain the chosen vertex in
every source SCC. Extending those choices to all SCCs introduces no extra
choice: every nonsource header is forced by its incoming cross edges. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OeisLooplessDigraph (V : Type u) :=
  {relation : V → V → Prop // Loopless relation}

def OeisSourceElectionFamily (V : Type u) :=
  Sigma (fun graph : OeisLooplessDigraph V =>
    {election : HeaderElection graph.val //
      OeisUniqueCycleHeaders (electionRelation graph.val election) none})

def OeisComponentHeaderFamily (V : Type u) :=
  Sigma (fun graph : OeisLooplessDigraph V =>
    {header : ComponentHeaderAssignment graph.val //
      (∀ C, T1T2Collapse (componentRelation graph.val C) (header C)) ∧
      ∀ a b, graph.val a b → componentOf graph.val a ≠ componentOf graph.val b →
        b = (header (componentOf graph.val b)).val})

theorem oeis_source_election_collapse_iff (vertices : FiniteListing V)
    (E : V → V → Prop) (election : HeaderElection E) :
    OeisUniqueCycleHeaders (electionRelation E election) none ↔
      T1T2Collapse (electionRelation E election) none :=
  (oeis_unique_cycle_headers_hu_iff (election_virtual_flow vertices E election)).trans
    (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete
      (election_virtual_flow vertices E election)).symm

theorem oeis_election_all_headers_unique (E : V → V → Prop) (election : HeaderElection E)
    (first second : ComponentHeaderAssignment E)
    (left : ElectionHeaderConditions E election first)
    (right : ElectionHeaderConditions E election second) : first = second := by
  classical
  funext C
  by_cases source : Source (Condensation E) C
  · exact Subtype.ext ((left.elected ⟨C, source⟩).trans (right.elected ⟨C, source⟩).symm)
  · apply non_source_entry_header_unique E C source
    · intro a b edge member outside
      exact (left.real_entry a b edge (fun same => outside (same.trans member))).trans
        (congrArg (fun D => (first D).val) member)
    · intro a b edge member outside
      exact (right.real_entry a b edge (fun same => outside (same.trans member))).trans
        (congrArg (fun D => (second D).val) member)

noncomputable def oeisSourceElectionAllHeaders (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) : ComponentHeaderAssignment pair.fst.val :=
  Classical.choose (election_reducible_supplies_headers vertices pair.fst.val pair.snd.val
    ((oeis_source_election_collapse_iff vertices pair.fst.val pair.snd.val).mp pair.snd.property))

theorem oeis_source_election_all_headers_conditions (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) :
    ElectionHeaderConditions pair.fst.val pair.snd.val (oeisSourceElectionAllHeaders vertices pair) :=
  Classical.choose_spec (election_reducible_supplies_headers vertices pair.fst.val pair.snd.val
    ((oeis_source_election_collapse_iff vertices pair.fst.val pair.snd.val).mp pair.snd.property))

noncomputable def compileOeisSourceElection (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) : OeisComponentHeaderFamily V :=
  ⟨pair.fst, oeisSourceElectionAllHeaders vertices pair,
    (oeis_source_election_all_headers_conditions vertices pair).collapse,
    (oeis_source_election_all_headers_conditions vertices pair).real_entry⟩

def extractOeisSourceElection (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) : OeisSourceElectionFamily V :=
  ⟨data.fst, ⟨fun C => data.snd.val C.val,
    (oeis_source_election_collapse_iff vertices data.fst.val _).mpr
      (election_headers_imply_reducible vertices data.fst.val _ data.snd.val
        ⟨data.snd.property.1, data.snd.property.2, fun _ => rfl⟩)⟩⟩

theorem oeis_source_election_extract_compile (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) :
    extractOeisSourceElection vertices (compileOeisSourceElection vertices pair) = pair := by
  apply Sigma.ext (show (extractOeisSourceElection vertices (compileOeisSourceElection vertices pair)).fst = pair.fst from rfl)
  apply heq_of_eq
  apply Subtype.ext
  funext C
  exact Subtype.ext ((oeis_source_election_all_headers_conditions vertices pair).elected C)

theorem oeis_source_election_compile_extract (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) :
    compileOeisSourceElection vertices (extractOeisSourceElection vertices data) = data := by
  apply Sigma.ext (show (compileOeisSourceElection vertices (extractOeisSourceElection vertices data)).fst = data.fst from rfl)
  apply heq_of_eq
  apply Subtype.ext
  exact oeis_election_all_headers_unique data.fst.val _ _ data.snd.val
    (oeis_source_election_all_headers_conditions vertices (extractOeisSourceElection vertices data))
    ⟨data.snd.property.1, data.snd.property.2, fun _ => rfl⟩

noncomputable def oeisLooplessDigraphListing (vertices : FiniteListing V) :
    FiniteListing (OeisLooplessDigraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisHeaderElectionListing (vertices : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (HeaderElection E) :=
  piListing (subtypeListing (quotientListing vertices (sccSetoid E)) (Source (Condensation E)))
    (fun C => subtypeListing vertices (fun v => componentOf E v = C.val))
    (canonicalHeaderElection E)

noncomputable def oeisComponentHeaderListing (vertices : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (ComponentHeaderAssignment E) :=
  piListing (quotientListing vertices (sccSetoid E))
    (fun C => subtypeListing vertices (fun v => componentOf E v = C))
    (fun C => ⟨Classical.choose (component_representative E C),
      Classical.choose_spec (component_representative E C)⟩)

noncomputable def oeisSourceElectionListing (vertices : FiniteListing V) :
    FiniteListing (OeisSourceElectionFamily V) :=
  sigmaListing (oeisLooplessDigraphListing vertices)
    (fun graph => subtypeListing (oeisHeaderElectionListing vertices graph.val) _)

noncomputable def oeisComponentHeaderFamilyListing (vertices : FiniteListing V) :
    FiniteListing (OeisComponentHeaderFamily V) :=
  sigmaListing (oeisLooplessDigraphListing vertices)
    (fun graph => subtypeListing (oeisComponentHeaderListing vertices graph.val) _)

theorem oeis_source_election_all_header_count (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisSourceElectionListing vertices⟩ =
      finiteCardinality ⟨oeisComponentHeaderFamilyListing vertices⟩ :=
  cardinality_bijection _ _ (compileOeisSourceElection vertices) (extractOeisSourceElection vertices)
    (oeis_source_election_extract_compile vertices) (oeis_source_election_compile_extract vertices)

def oeisComponentHeaderPartition (E : V → V → Prop) (header : ComponentHeaderAssignment E) :
    PointedPartition (Option V) none where
  owner := fun v => match v with
    | none => none
    | some a => some (header (componentOf E a)).val
  root := rfl
  noRoot := by intro v different; cases v with
    | none => exact False.elim (different rfl)
    | some _ => intro same; cases same
  idempotent := by intro v; cases v with
    | none => rfl
    | some a => exact congrArg some (congrArg (fun C => (header C).val) (header (componentOf E a)).property)

theorem oeis_component_header_owner_scc_iff (E : V → V → Prop)
    (header : ComponentHeaderAssignment E) (a b : V) :
    (oeisComponentHeaderPartition E header).owner (some a) =
      (oeisComponentHeaderPartition E header).owner (some b) ↔ SameSCC E a b := by
  constructor
  · intro same
    have chosen : (header (componentOf E a)).val = (header (componentOf E b)).val := Option.some.inj same
    exact component_eq_iff.mp ((header (componentOf E a)).property.symm.trans
      ((congrArg (componentOf E) chosen).trans (header (componentOf E b)).property))
  · intro same
    exact congrArg (fun C => some (header C).val) (component_eq_iff.mpr same)

end ReducibleFlow.Formal

