module
public import SelfcoreNativeSeedAssignmentLabels
public import EquivariantPointedDecorationReindexing

@[expose] public section

/-! Whole independent source continuations on ACTUAL native seed return rows.
The terminal tag function, every guarded matrix and the entire retained-row
continuation have BOTH inverse maps. This does not identify the remaining
matrix/tag interleaving with SelfcoreLiteralNativeChainCode. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcorePhysicalTaggedReverseBody
    (rest : List (List Nat × Nat)) (R : Type) (rows : FiniteListing R)
    (assignment : R → Fin (rest.length+1)) (targets : Nat) : Type :=
  (_matrix : {_matrix : ExitLiftEdges (Fin targets) R (fun a => ¬ (assignment a).val<rest.length) //
    standaloneValidHeaderSelfcoreReverseGuard rest
      (selectionSize rows.elements (fun a => (assignment a).val<rest.length))=true}) ×
  SelfcorePhysicalTaggedReverseCode rest _
    (selfcorePhysicalReverseRetainedRows rows rest.length assignment)
    (selfcorePhysicalReverseRetainedAssignment rest.length assignment)

noncomputable def selfcorePhysicalWHOLETaggedBodyRowLabels
    (rest : List (List Nat × Nat)) {S R : Type} (source : FiniteListing S) (target : FiniteListing R)
    (labels : LabelIso S R) (first : S → Fin (rest.length+1)) (second : R → Fin (rest.length+1))
    (same : ∀ a,second (labels.forward a)=first a) (targets : Nat) :
  LabelIso (SelfcorePhysicalTaggedReverseBody rest S source first targets)
    (SelfcorePhysicalTaggedReverseBody rest R target second targets) := by
  let matrices := selfcoreExitMatrixRowRelabel (T := Fin targets) labels
    (fun a => ¬ (first a).val<rest.length) (fun a => ¬ (second a).val<rest.length)
    (fun a => by rw [same a])
  have populations := selection_size_marked_relabel source target labels
    (fun a => (first a).val<rest.length) (fun a => (second a).val<rest.length)
    (fun a => by rw [same a])
  let qualified := markedSubtypeLabels matrices
    (fun _ => standaloneValidHeaderSelfcoreReverseGuard rest
      (selectionSize source.elements (fun a => (first a).val<rest.length))=true)
    (fun _ => standaloneValidHeaderSelfcoreReverseGuard rest
      (selectionSize target.elements (fun a => (second a).val<rest.length))=true)
    (fun _ => by rw [populations])
  let retained := selfcorePhysicalRetainedRowLabels labels rest.length first second same
  let continuation := selfcorePhysicalWHOLETaggedCodeRowRelabel rest _ _
    (selfcorePhysicalReverseRetainedRows source rest.length first)
    (selfcorePhysicalReverseRetainedRows target rest.length second) retained
    (selfcorePhysicalReverseRetainedAssignment rest.length first)
    (selfcorePhysicalReverseRetainedAssignment rest.length second)
    (selfcore_physical_retained_ALL_reduced_assignments_exact labels rest.length first second same)
  exact {
    forward := fun code => ⟨qualified.forward code.fst,continuation.forward code.snd⟩
    backward := fun code => ⟨qualified.backward code.fst,continuation.backward code.snd⟩
    left_inverse := by
      rintro ⟨matrix,tail⟩
      exact (congrArg (fun m => (⟨m,continuation.backward (continuation.forward tail)⟩ :
          SelfcorePhysicalTaggedReverseBody rest S source first targets)) (qualified.left_inverse matrix)).trans
        (congrArg (fun t => (⟨matrix,t⟩ : SelfcorePhysicalTaggedReverseBody rest S source first targets))
          (continuation.left_inverse tail))
    right_inverse := by
      rintro ⟨matrix,tail⟩
      exact (congrArg (fun m => (⟨m,continuation.forward (continuation.backward tail)⟩ :
          SelfcorePhysicalTaggedReverseBody rest R target second targets)) (qualified.right_inverse matrix)).trans
        (congrArg (fun t => (⟨matrix,t⟩ : SelfcorePhysicalTaggedReverseBody rest R target second targets))
          (continuation.right_inverse tail)) }

noncomputable def SelfcoreNativeSeedWholeSourceCode {parts : Nat} (seed : SelfcoreNativeChainState parts)
    (rest : List (List Nat × Nat)) (targets : Nat) : Type :=
  (assignment : {a : seed.carrier // seed.returned.graph.val (some a) none} → Fin (rest.length+1)) ×
    SelfcorePhysicalTaggedReverseBody rest _
      (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)) assignment targets

public noncomputable def seedRows {parts : Nat} (seed : SelfcoreNativeChainState parts) :
    FiniteListing {a : seed.carrier // seed.returned.graph.val (some a) none} :=
  subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)

public noncomputable def emptySumSeedLabels {parts : Nat} (seed : SelfcoreNativeChainState parts) :
    LabelIso (Sum (Fin 0) (Fin (seedRows seed).elements.length))
      {a : seed.carrier // seed.returned.graph.val (some a) none} where
  forward := fun a => match a with
    | .inl a => Fin.elim0 a
    | .inr a => (selfcoreNativeSeedReturnRowLabels seed).forward a
  backward := fun a => .inr ((selfcoreNativeSeedReturnRowLabels seed).backward a)
  left_inverse := by
    intro a
    cases a with
    | inl a => exact Fin.elim0 a
    | inr a => exact congrArg Sum.inr ((selfcoreNativeSeedReturnRowLabels seed).left_inverse a)
  right_inverse := fun a => (selfcoreNativeSeedReturnRowLabels seed).right_inverse a

noncomputable def selfcoreNativeSeedWHOLESourceTaggedLabels {parts : Nat}
    (seed : SelfcoreNativeChainState parts) (rest : List (List Nat × Nat)) (targets : Nat) :
  LabelIso (SelfcorePhysicalTaggedReverseCode (([(seedRows seed).elements.length],targets)::rest)
    (Fin 0) (finListing 0) (fun a => Fin.elim0 a))
    (SelfcoreNativeSeedWholeSourceCode seed rest targets) := by
  let assignments := selfcoreNativeSeedAssignmentLabels seed (rest.length+1)
  let bodies := fun tag : Fin (seedRows seed).elements.length → Fin (rest.length+1) =>
    selfcorePhysicalWHOLETaggedBodyRowLabels rest
      (sumListing (finListing 0) (finListing (seedRows seed).elements.length)) (seedRows seed)
      (emptySumSeedLabels seed) (Sum.elim (fun a => Fin.elim0 a) tag) (assignments.forward tag)
      (fun a => by
        cases a with
        | inl a => exact Fin.elim0 a
        | inr a => exact selfcore_actual_NATIVE_seed_ALL_finite_row_tags_recovered seed (rest.length+1) tag a) targets
  let tagged : LabelIso
      (SelfcorePhysicalTaggedReverseCode (([(seedRows seed).elements.length],targets)::rest)
        (Fin 0) (finListing 0) (fun a => Fin.elim0 a))
      ((tag : Fin (seedRows seed).elements.length → Fin (rest.length+1)) ×
        SelfcorePhysicalTaggedReverseBody rest _ (seedRows seed) (assignments.forward tag) targets) := {
    forward := fun code => ⟨code.fst,(bodies code.fst).forward code.snd⟩
    backward := fun code => ⟨code.fst,(bodies code.fst).backward code.snd⟩
    left_inverse := by
      rintro ⟨tag,body⟩
      exact congrArg (fun b => (⟨tag,b⟩ : SelfcorePhysicalTaggedReverseCode
        (([(seedRows seed).elements.length],targets)::rest) (Fin 0) (finListing 0) (fun a => Fin.elim0 a)))
        ((bodies tag).left_inverse body)
    right_inverse := by
      rintro ⟨tag,body⟩
      exact congrArg (fun b => Sigma.mk tag b) ((bodies tag).right_inverse body) }
  exact tagged.trans (dependentSigmaReindexLabels assignments
    (fun assignment => SelfcorePhysicalTaggedReverseBody rest _ (seedRows seed) assignment targets))

noncomputable def selfcoreNativeSeedWHOLESourceRawLabels {parts : Nat}
    (seed : SelfcoreNativeChainState parts) (rest : List (List Nat × Nat)) (targets : Nat) :
  LabelIso (SelfcorePhysicalReverseCode
      (([(subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length],targets)::rest)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a))
    (SelfcoreNativeSeedWholeSourceCode seed rest targets) :=
  (selfcorePhysicalWHOLETaggedReverseCodeLabels
    (([(seedRows seed).elements.length],targets)::rest) (Fin 0) (finListing 0) (fun a => Fin.elim0 a)).trans
    (selfcoreNativeSeedWHOLESourceTaggedLabels seed rest targets)

noncomputable def selfcoreNativeSeedWholeSourceCodeListing {parts : Nat}
    (seed : SelfcoreNativeChainState parts) (rest : List (List Nat × Nat)) (targets : Nat) :
    FiniteListing (SelfcoreNativeSeedWholeSourceCode seed rest targets) := by
  let labels := selfcoreNativeSeedWHOLESourceRawLabels seed rest targets
  let source := selfcorePhysicalReverseCodeListing (([(seedRows seed).elements.length],targets)::rest)
    (Fin 0) (finListing 0) (fun a => Fin.elim0 a)
  exact listingFromCover (source.elements.map labels.forward) (fun code =>
    List.mem_map.mpr ⟨labels.backward code,source.complete _,labels.right_inverse code⟩)

theorem selfcore_actual_NATIVE_seed_WHOLE_source_continuation_raw_count {parts : Nat}
    (seed : SelfcoreNativeChainState parts) (rest : List (List Nat × Nat)) (targets : Nat) :
  (finiteCardinality ⟨selfcoreNativeSeedWholeSourceCodeListing seed rest targets⟩ : Int)=
    standaloneValidHeaderSelfcoreRawReverse
      (([(subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length],targets)::rest)
      (selfcorePhysicalHistogram (finListing 0) (rest.length+1) (fun a => Fin.elim0 a)) := by
  let labels := selfcoreNativeSeedWHOLESourceRawLabels seed rest targets
  have cardinal := cardinality_bijection
    ⟨selfcorePhysicalReverseCodeListing (([(seedRows seed).elements.length],targets)::rest)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a)⟩
    ⟨selfcoreNativeSeedWholeSourceCodeListing seed rest targets⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [← cardinal]
  exact selfcore_physical_reverse_CODES_WHOLE_actual_raw_evaluator_count
    (([(seedRows seed).elements.length],targets)::rest) (Fin 0) (finListing 0) (fun a => Fin.elim0 a)

theorem selfcore_actual_NATIVE_seed_WHOLE_source_ALL_initial_tags_and_matrix_cells_exact {parts : Nat}
    (seed : SelfcoreNativeChainState parts) (rest : List (List Nat × Nat)) (targets : Nat)
    (code : SelfcorePhysicalTaggedReverseCode (([(seedRows seed).elements.length],targets)::rest)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a)) :
  let native := (selfcoreNativeSeedWHOLESourceTaggedLabels seed rest targets).forward code
  (∀ q,native.fst ((selfcoreNativeSeedReturnRowLabels seed).forward q)=code.fst q) ∧
    ∀ q t,native.snd.fst.val.val ((selfcoreNativeSeedReturnRowLabels seed).forward q) t=
      code.snd.fst.val.val (.inr q) t := by
  constructor
  · exact selfcore_actual_NATIVE_seed_ALL_finite_row_tags_recovered seed (rest.length+1) code.fst
  · intro q t
    change code.snd.fst.val.val
      ((emptySumSeedLabels seed).backward ((selfcoreNativeSeedReturnRowLabels seed).forward q)) t=_
    change code.snd.fst.val.val (.inr
      ((selfcoreNativeSeedReturnRowLabels seed).backward ((selfcoreNativeSeedReturnRowLabels seed).forward q))) t=_
    rw [(selfcoreNativeSeedReturnRowLabels seed).left_inverse]

noncomputable def SelfcoreNativeSeedAlignedWholeSourceCode {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (outerDegree : Nat) : Type :=
  match levels with
  | [] => SelfcoreNativeSeedWholeSourceCode seed [] outerDegree
  | level::remaining => SelfcoreNativeSeedWholeSourceCode seed
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree)
      (selfcoreLiteralMLevelKey level).2.2

noncomputable def selfcoreNativeSeedAlignedWholeSourceCodeListing {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (outerDegree : Nat) :
    FiniteListing (SelfcoreNativeSeedAlignedWholeSourceCode levels seed outerDegree) :=
  match levels with
  | [] => selfcoreNativeSeedWholeSourceCodeListing seed [] outerDegree
  | level::remaining => selfcoreNativeSeedWholeSourceCodeListing seed
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree)
      (selfcoreLiteralMLevelKey level).2.2

noncomputable def selfcoreNativeSeedAlignedWHOLESourceLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (outerDegree : Nat) :
  LabelIso (SelfcorePhysicalReverseCode
      (selfcoreNativeChainParentAlignedSchedule levels ((seedRows seed).elements.length::terminalTail) outerDegree)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a))
    (SelfcoreNativeSeedAlignedWholeSourceCode levels seed outerDegree) := by
  cases levels with
  | nil => exact selfcoreNativeSeedWHOLESourceRawLabels seed [] outerDegree
  | cons level remaining =>
    exact selfcoreNativeSeedWHOLESourceRawLabels seed
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) outerDegree)
      (selfcoreLiteralMLevelKey level).2.2

theorem selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_fsum_count {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (outerDegree : Nat) :
  (finiteCardinality ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed outerDegree⟩ : Int)=
    standaloneValidHeaderSelfcoreFsumRaw
      (selfcoreNativeChainSourceHistory levels ((subtypeListing seed.vertices
        (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
      (selfcoreNativeChainSourceDegrees levels outerDegree) := by
  let row := (seedRows seed).elements.length::terminalTail
  let labels := selfcoreNativeSeedAlignedWHOLESourceLabels levels seed terminalTail outerDegree
  have cardinal := cardinality_bijection
    ⟨selfcorePhysicalReverseCodeListing (selfcoreNativeChainParentAlignedSchedule levels row outerDegree)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a)⟩
    ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed outerDegree⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [← cardinal]
  have count := selfcore_physical_reverse_CODES_WHOLE_actual_fsum_initial_count
    (selfcoreNativeChainSourceHistory levels row) (selfcoreNativeChainSourceDegrees levels outerDegree)
  rw [selfcore_native_WHOLE_literal_context_schedule_parent_degrees_exact] at count
  exact count

theorem selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_packed_count {parts : Nat}
    (n : Nat) (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (outerDegree : Nat)
    (budget : (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length+
      (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
  (finiteCardinality ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed outerDegree⟩ : Int)=
    standaloneValidHeaderSelfcoreFsumPacked (n+1)
      (selfcoreNativeChainSourceHistory levels ((subtypeListing seed.vertices
        (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
      (selfcoreNativeChainSourceDegrees levels outerDegree) := by
  let row := (seedRows seed).elements.length::terminalTail
  have mass := selfcore_native_COMPLETE_literal_zipped_source_Q_mass_exact levels row outerDegree
  have capacity : standaloneValidHeaderSelfcorePrefixQMass
      ((selfcoreNativeChainSourceHistory levels row).zip (selfcoreNativeChainSourceDegrees levels outerDegree))≤n := by
    rw [mass]
    exact budget
  exact (selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_fsum_count levels seed terminalTail outerDegree).trans
    (standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n
      (selfcoreNativeChainSourceHistory levels row) (selfcoreNativeChainSourceDegrees levels outerDegree) capacity).symm

end ReducibleFlow.Formal

