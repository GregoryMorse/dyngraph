module
public import SelfcoreNativeSourceStepInterleaving
public import SelfcoreWholeChainGraphInjectivity

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcoreLiteralNativeChainExitCode (levels : List SelfcoreLiteralMLevel)
    (seed : SelfcoreNativeChainState (levels.length+1)) (targets : Nat) :=
  (code : SelfcoreLiteralNativeChainCode levels seed) ×
    ExitLiftEdges (Fin targets)
      {a : (selfcoreLiteralNativeChainProduce levels seed code).carrier //
        (selfcoreLiteralNativeChainProduce levels seed code).returned.graph.val (some a) none} (fun _ => True)

noncomputable def selfcoreNativeSourceEmptyMChainExitLabels (seed : SelfcoreNativeChainState 1) (targets : Nat) :
    LabelIso (SelfcoreLiteralNativeChainExitCode [] seed targets)
      (SelfcoreNativeSeedAlignedWholeSourceCode [] seed targets) where
  forward := fun code => ⟨seed.assignment,
    ⟨⟨⟨code.snd.val,code.snd.property.1,fun a _ => code.snd.property.2 a trivial⟩,rfl⟩,()⟩⟩
  backward := fun code => ⟨(),⟨code.snd.fst.val.val,code.snd.fst.val.property.1,
    fun a _ => code.snd.fst.val.property.2 a (by simp)⟩⟩
  left_inverse := by
    rintro ⟨code,matrix⟩
    change Unit at code
    cases code
    rfl
  right_inverse := by
    rintro ⟨assignment,⟨matrix,tail⟩⟩
    have same : assignment=seed.assignment := by
      funext a
      apply Fin.ext
      have first := (assignment a).isLt
      have second := (seed.assignment a).isLt
      change (assignment a).val<1 at first
      omega
    cases same
    change Unit at tail
    cases tail
    rfl

noncomputable def selfcoreNativeEmptyMChainExitCodeListing (seed : SelfcoreNativeChainState 1) (targets : Nat) :=
  listingViaLabels (selfcoreNativeSourceEmptyMChainExitLabels seed targets)
    (selfcoreNativeSeedAlignedWholeSourceCodeListing [] seed targets)

theorem selfcore_native_EMPTY_M_chain_actual_outer_exit_WHOLE_fsum_count
    (seed : SelfcoreNativeChainState 1) (terminalTail : List Nat) (targets : Nat) :
    (finiteCardinality ⟨selfcoreNativeEmptyMChainExitCodeListing seed targets⟩ : Int)=
      standaloneValidHeaderSelfcoreFsumRaw
        (selfcoreNativeChainSourceHistory [] ((subtypeListing seed.vertices
          (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
        (selfcoreNativeChainSourceDegrees [] targets) := by
  let labels := selfcoreNativeSourceEmptyMChainExitLabels seed targets
  rw [cardinality_bijection _ ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing [] seed targets⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_fsum_count [] seed terminalTail targets

theorem selfcore_native_EMPTY_M_chain_actual_outer_exit_WHOLE_packed_count
    (n : Nat) (seed : SelfcoreNativeChainState 1) (terminalTail : List Nat) (targets : Nat)
    (budget : (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length≤n) :
    (finiteCardinality ⟨selfcoreNativeEmptyMChainExitCodeListing seed targets⟩ : Int)=
      standaloneValidHeaderSelfcoreFsumPacked (n+1)
        (selfcoreNativeChainSourceHistory [] ((subtypeListing seed.vertices
          (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
        (selfcoreNativeChainSourceDegrees [] targets) := by
  let labels := selfcoreNativeSourceEmptyMChainExitLabels seed targets
  rw [cardinality_bijection _ ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing [] seed targets⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_packed_count n [] seed terminalTail targets
    (by simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using budget)

theorem selfcore_native_EMPTY_M_chain_outer_exit_source_BOTH_inverse_maps
    (seed : SelfcoreNativeChainState 1) (targets : Nat) :
    (∀ code,(selfcoreNativeSourceEmptyMChainExitLabels seed targets).backward
      ((selfcoreNativeSourceEmptyMChainExitLabels seed targets).forward code)=code) ∧
    (∀ code,(selfcoreNativeSourceEmptyMChainExitLabels seed targets).forward
      ((selfcoreNativeSourceEmptyMChainExitLabels seed targets).backward code)=code) :=
  ⟨(selfcoreNativeSourceEmptyMChainExitLabels seed targets).left_inverse,
    (selfcoreNativeSourceEmptyMChainExitLabels seed targets).right_inverse⟩

/-! Fixed-level graphs on the actual common physical carrier. Graph recovery
removes all multiplicity from initial tags, M choices and the final A matrix. -/
section FixedLevelGraphs
variable {parts : Nat} (levels : List SelfcoreLiteralMLevel)
  (seed : SelfcoreNativeChainState parts) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)

noncomputable def SelfcoreNativeFixedLevelGraphFamily :=
  {graph : StrongRootedGraph (SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size)
    (selfcoreFixedPhysicalOuterRoot levels seed.carrier size) //
    ∃ code,selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code=graph}

noncomputable def selfcoreNativeFixedLevelGraphCodeLabels :
    LabelIso (SelfcoreNativeFixedLevelGraphFamily levels seed size primitive)
      (SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))) where
  forward := fun graph => Classical.choose graph.property
  backward := fun code => ⟨selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code,code,rfl⟩
  left_inverse := by
    intro graph
    exact Subtype.ext (Classical.choose_spec graph.property)
  right_inverse := by
    intro code
    apply selfcore_WHOLE_native_seed_graph_map_injective levels seed size primitive
    exact Classical.choose_spec (show ∃ other,
      selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive other=
        selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code from ⟨code,rfl⟩)

noncomputable def selfcoreNativeFixedLevelGraphListing :=
  listingViaLabels (selfcoreNativeFixedLevelGraphCodeLabels levels seed size primitive)
    (selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))

noncomputable def selfcoreNativeFixedLevelGraphSourceLabels (terminalTail : List Nat) :
    LabelIso (SelfcoreNativeFixedLevelGraphFamily levels seed size primitive)
      (SelfcorePhysicalReverseCode
        (selfcoreNativeChainParentAlignedSchedule levels
          ((subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail)
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
        (Fin 0) (finListing 0) (fun a => Fin.elim0 a)) := by
  let source := selfcoreLiteralSOURCE_NATIVE_WHOLESeedChainMatrixLabels levels seed terminalTail
    (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))
  exact (selfcoreNativeFixedLevelGraphCodeLabels levels seed size primitive).trans
    ⟨source.backward,source.forward,source.right_inverse,source.left_inverse⟩

theorem selfcore_native_fixed_level_actual_graph_SOURCE_BOTH_inverse_maps (terminalTail : List Nat) :
    (∀ graph,(selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).backward
      ((selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).forward graph)=graph) ∧
    (∀ code,(selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).forward
      ((selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).backward code)=code) :=
  ⟨(selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).left_inverse,
    (selfcoreNativeFixedLevelGraphSourceLabels levels seed size primitive terminalTail).right_inverse⟩

theorem selfcore_native_fixed_level_WHOLE_actual_graph_raw_fsum_count (terminalTail : List Nat) :
    (finiteCardinality ⟨selfcoreNativeFixedLevelGraphListing levels seed size primitive⟩ : Int)=
      standaloneValidHeaderSelfcoreFsumRaw
        (selfcoreNativeChainSourceHistory levels ((subtypeListing seed.vertices
          (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))) := by
  let labels := selfcoreNativeFixedLevelGraphCodeLabels levels seed size primitive
  rw [cardinality_bijection _ ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed
    (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact selfcore_actual_NATIVE_WHOLE_seed_chain_final_A_literal_raw_fsum_count levels seed terminalTail _

theorem selfcore_native_fixed_level_WHOLE_actual_graph_packed_fsum_count
    (n : Nat) (terminalTail : List Nat)
    (budget : (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length+
      (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    (finiteCardinality ⟨selfcoreNativeFixedLevelGraphListing levels seed size primitive⟩ : Int)=
      standaloneValidHeaderSelfcoreFsumPacked (n+1)
        (selfcoreNativeChainSourceHistory levels ((subtypeListing seed.vertices
          (fun a => seed.returned.graph.val (some a) none)).elements.length::terminalTail))
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))) := by
  let labels := selfcoreNativeFixedLevelGraphCodeLabels levels seed size primitive
  rw [cardinality_bijection _ ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed
    (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact selfcore_actual_NATIVE_WHOLE_seed_chain_final_A_literal_packed_fsum_count n levels seed terminalTail _ budget

end FixedLevelGraphs
end ReducibleFlow.Formal

