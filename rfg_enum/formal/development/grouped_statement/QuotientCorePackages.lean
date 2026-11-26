module
public import QuotientCoreModels
public import CoreCountingPackages
public import MarkedCoreHierarchyRelabeling

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

/-- The original canonical quotient is one exact realization. Existence
uses no graph-count or marked-validity assumption. -/
theorem quotient_core_native_coordinates (state : MarkedStrongState.{u}) :
    QuotientCoreCoordinates state (canonicalMarkedCleanCore state) (canonicalMarkedCoreVertex state) :=
  ⟨canonical_marked_core_vertex_onto state, canonical_marked_core_vertex_eq_iff state,
    rfl, rfl, fun _ => Iff.rfl⟩

/-- Exact fiber/edge coordinates force the supplied quotient to be
isomorphic to the canonical one. The inverse is proof-side only; the public
coordinate law contains no representative-selection algorithm or count. -/
def quotientCoreIso (state core : MarkedStrongState.{u})
    (label : state.carrier → core.carrier) (coordinates : QuotientCoreCoordinates state core label) :
    GraphIso (canonicalMarkedCleanCore state).relation core.relation := by
  let forward : CanonicalMarkedCoreVertex state → core.carrier :=
    Quotient.lift label (fun a b same => (coordinates.fibers a b).mpr same)
  have injective : Function.Injective forward := by
    intro a b same
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        exact Quotient.sound ((coordinates.fibers a b).mp same)
  have onto : Function.Surjective forward := by
    intro q
    obtain ⟨a, same⟩ := coordinates.onto q
    exact ⟨canonicalMarkedCoreVertex state a, same⟩
  let labels := Equiv.ofBijective forward ⟨injective,onto⟩
  refine ⟨labels,labels.symm,labels.symm_apply_apply,labels.apply_symm_apply,?_⟩
  intro a b
  change quotientRelation state.relation (canonicalMarkedCoreVertex state) a b ↔
    core.relation (forward a) (forward b)
  rw [coordinates.edges]
  constructor
  · rintro ⟨different,x,y,left,right,edge⟩
    exact ⟨fun same => different (injective same),x,y,
      congrArg forward left,congrArg forward right,edge⟩
  · rintro ⟨different,x,y,left,right,edge⟩
    exact ⟨fun same => different (congrArg forward same),x,y,
      injective left,injective right,edge⟩

theorem quotient_core_iso_project (state core : MarkedStrongState.{u}) label coordinates a :
    (quotientCoreIso state core label coordinates).forward (canonicalMarkedCoreVertex state a)=label a := rfl

theorem quotient_core_geometry_from_native (native : CoreCountingSpecification.{u,v})
    (state core : MarkedStrongState.{u}) label (coordinates : QuotientCoreCoordinates state core label) :
    QuotientCoreGeometryLaw state core label := by
  let iso := quotientCoreIso state core label coordinates
  have projects a : iso.forward (canonicalMarkedCoreVertex state a)=label a := rfl
  have roots : iso.forward (canonicalMarkedCleanCore state).header=core.header := coordinates.header.symm
  have marks : ∀ q, (canonicalMarkedCleanCore state).marks q ↔ core.marks (iso.forward q) := by
    intro q
    rw [coordinates.marks]
    constructor
    · rintro ⟨a,marked,same⟩
      exact ⟨a,marked,congrArg iso.forward same⟩
    · rintro ⟨a,marked,same⟩
      exact ⟨a,marked,iso_injective iso same⟩
  have backwardRoots : iso.backward core.header=(canonicalMarkedCleanCore state).header :=
    (congrArg iso.backward roots).symm.trans (iso.left_inverse _)
  have backwardMarks : ∀ q, core.marks q ↔ (canonicalMarkedCleanCore state).marks (iso.backward q) := by
    intro q
    have mapped := marks (iso.backward q)
    rw [iso.right_inverse] at mapped
    exact mapped.symm
  constructor
  · intro a same
    exact native.header state a ((canonical_marked_core_vertex_eq_iff state _ _).mpr
      ((coordinates.fibers _ _).mp same))
  · intro a b marked same
    exact native.marks state a b marked ((canonical_marked_core_vertex_eq_iff state _ _).mpr
      ((coordinates.fibers _ _).mp same))
  · intro S e maximal a
    exact (coordinates.fibers a e).trans
      ((canonical_marked_core_vertex_eq_iff state a e).symm.trans (native.maximal state S e maximal a))
  · intro a rootKind
    exact (native.eachRoot state a rootKind).trans (by
      simpa only [projects,canonicalMarkedCleanCore] using marked_state_root_validity_relabel
        (canonicalMarkedCleanCore state) core iso (canonicalMarkedCoreVertex state a))
  · exact (native.joint state).trans (marked_state_joint_validity_relabel
      (canonicalMarkedCleanCore state) core iso marks)
  · exact marked_core_selfcore_shape_relabel (canonicalMarkedCleanCore state) core iso roots marks (native.shape state)
  · intro region
    simpa only [projects] using marked_core_inflatable_position_relabel
      (canonicalMarkedCleanCore state) core iso roots marks _ (native.maximalPosition state region)
  · intro q position
    have original := marked_core_inflatable_position_relabel core (canonicalMarkedCleanCore state)
      iso.symm backwardRoots backwardMarks q position
    obtain ⟨region,same,unique⟩ := native.positions state (iso.backward q) original
    refine ⟨region,?_,?_⟩
    · have mapped := congrArg iso.forward same
      simpa only [projects,iso.right_inverse] using mapped
    · intro other image
      apply unique other
      apply iso_injective iso
      simpa only [projects,iso.right_inverse] using image

/-- Both directions retain all eight geometric clauses and all four
physical counts. The new law additionally applies to every exact quotient
coordinate system, without exposing the old quotient/listing constructor. -/
theorem quotient_core_counting_specification_iff :
    QuotientCoreCountingSpecification.{u,v} ↔ CoreCountingSpecification.{u,v} := by
  constructor
  · intro h
    have geometry state := h.geometry state (canonicalMarkedCleanCore state)
      (canonicalMarkedCoreVertex state) (quotient_core_native_coordinates state)
    exact ⟨fun state => (geometry state).header,fun state => (geometry state).marks,
      fun state => (geometry state).maximal,fun state => (geometry state).eachRoot,
      fun state => (geometry state).joint,fun state => (geometry state).shape,
      fun state => (geometry state).maximalPosition,fun state => (geometry state).positions,
      h.frameCount,h.markedFrameCount,h.allocationCount,h.markedAllocationCount⟩
  · intro h
    refine ⟨?_,quotient_core_geometry_from_native h,h.frameCount,h.markedFrameCount,
      h.allocationCount,h.markedAllocationCount⟩
    intro state
    exact ⟨canonicalMarkedCleanCore state,canonicalMarkedCoreVertex state,quotient_core_native_coordinates state⟩

theorem quotient_core_counting_package : QuotientCoreCountingSpecification.{u,v} :=
  quotient_core_counting_specification_iff.mpr core_counting_package

end ReducibleFlow.Statement
