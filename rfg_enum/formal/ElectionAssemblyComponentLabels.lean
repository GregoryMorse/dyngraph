module
public import ElectionSCCAssemblyBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def electionAssemblyComponentLabels (data : ElectionSCCAssembly V) :
    LabelIso (Component data.relation) (Quotient data.partition) where
  forward := Quotient.lift (Quotient.mk data.partition)
    (fun a b same => @Quotient.sound V data.partition a b ((election_assembly_scc_iff data a b).mp same))
  backward := Quotient.lift (componentOf data.relation)
    (fun a b same => component_eq_iff.mpr ((election_assembly_scc_iff data a b).mpr same))
  left_inverse C := by
    induction C using Quotient.inductionOn with
    | h v => rfl
  right_inverse C := by
    induction C using Quotient.inductionOn with
    | h v => rfl

def electionAssemblyCondensationIso (data : ElectionSCCAssembly V) :
    GraphIso (Condensation data.relation) (BlockCross data.cross (Quotient.mk data.partition)) where
  forward := (electionAssemblyComponentLabels data).forward
  backward := (electionAssemblyComponentLabels data).backward
  left_inverse := (electionAssemblyComponentLabels data).left_inverse
  right_inverse := (electionAssemblyComponentLabels data).right_inverse
  edge_iff := by
    intro C D
    constructor
    · rintro ⟨different, a, b, aMember, bMember, edge⟩
      have differentLabels : (electionAssemblyComponentLabels data).forward C ≠
          (electionAssemblyComponentLabels data).forward D :=
        fun same => different (label_iso_injective (electionAssemblyComponentLabels data) same)
      have first : Quotient.mk data.partition a = (electionAssemblyComponentLabels data).forward C :=
        congrArg (electionAssemblyComponentLabels data).forward aMember
      have second : Quotient.mk data.partition b = (electionAssemblyComponentLabels data).forward D :=
        congrArg (electionAssemblyComponentLabels data).forward bMember
      exact (election_assembly_block_cross_iff data _ _).mp ⟨differentLabels, a, b, first, second, edge⟩
    · rintro ⟨different, a, b, aMember, bMember, edge⟩
      refine ⟨fun same => different (congrArg (electionAssemblyComponentLabels data).forward same), a, b, ?_, ?_, Or.inr edge⟩
      · exact (congrArg (electionAssemblyComponentLabels data).backward aMember).trans
          ((electionAssemblyComponentLabels data).left_inverse C)
      · exact (congrArg (electionAssemblyComponentLabels data).backward bMember).trans
          ((electionAssemblyComponentLabels data).left_inverse D)

theorem election_assembly_source_iff (data : ElectionSCCAssembly V) (C : Component data.relation) :
    Source (Condensation data.relation) C ↔
      Source (BlockCross data.cross (Quotient.mk data.partition)) ((electionAssemblyComponentLabels data).forward C) :=
  iso_source_iff (electionAssemblyCondensationIso data) C

def electionAssemblyFiberIso (data : ElectionSCCAssembly V) (C : Component data.relation) :
    GraphIso (componentRelation data.relation C)
      (data.regions ((electionAssemblyComponentLabels data).forward C)).val where
  forward v := ⟨v.val, congrArg (electionAssemblyComponentLabels data).forward v.property⟩
  backward v := ⟨v.val, (congrArg (electionAssemblyComponentLabels data).backward v.property).trans
    ((electionAssemblyComponentLabels data).left_inverse C)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl
  edge_iff a b := election_assembly_local_iff data _
    ⟨a.val, congrArg (electionAssemblyComponentLabels data).forward a.property⟩
    ⟨b.val, congrArg (electionAssemblyComponentLabels data).forward b.property⟩

theorem election_assembly_fiber_collapse_iff (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Component data.relation) (h : {v : V // componentOf data.relation v = C}) :
    T1T2Collapse (componentRelation data.relation C) h ↔
      T1T2Collapse (data.regions ((electionAssemblyComponentLabels data).forward C)).val
        ((electionAssemblyFiberIso data C).forward h) :=
  finite_graph_iso_collapse_iff (subtypeListing vertices _) (subtypeListing vertices _)
    (electionAssemblyFiberIso data C) h (fun v => component_relation_strong data.relation C h v)

theorem election_assembly_class_vertex (data : ElectionSCCAssembly V) (C : Component data.relation) (v : V) :
    componentOf data.relation v = C ↔
      Quotient.mk data.partition v = (electionAssemblyComponentLabels data).forward C :=
  ⟨congrArg (electionAssemblyComponentLabels data).forward,
    fun same => (congrArg (electionAssemblyComponentLabels data).backward same).trans
      ((electionAssemblyComponentLabels data).left_inverse C)⟩

end ReducibleFlow.Formal

