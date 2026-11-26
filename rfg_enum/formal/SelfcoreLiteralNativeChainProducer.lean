module
public import SelfcoreIndependentCountedAAssembly

@[expose] public section

/-! Complete arbitrary-length literal M chain producer. Every step is an
actual counted native graph/matrix construction on its physical carrier.
The code stores choices, not an assembled-graph correctness hypothesis. -/
namespace ReducibleFlow.Formal
open Classical

structure SelfcoreLiteralMLevel where
  size : Nat
  graph : FlatMarkedWholeIsGraph (Fin (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩

noncomputable def selfcoreLiteralMLevelKey (level : SelfcoreLiteralMLevel) : StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩

noncomputable def selfcoreLiteralMLevelFrame (level : SelfcoreLiteralMLevel) : List Nat × Nat :=
  ([(selfcoreLiteralMLevelKey level).1,(selfcoreLiteralMLevelKey level).2.1],(selfcoreLiteralMLevelKey level).2.2)

structure SelfcoreNativeChainState (parts : Nat) where
  carrier : Type
  vertices : FiniteListing carrier
  point : carrier
  mark : carrier
  returned : SelfcoreTowerReturnGraph carrier point
  assignment : {a : carrier // returned.graph.val (some a) none} → Fin parts

noncomputable def selfcoreLiteralNativeChainChoice (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2)) : Type :=
  (_current : Fin (selfcoreLiteralMLevelKey level).1 → Fin (remaining.length+1)) ×
    {_matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey level).2.2)
      {a : state.carrier // state.returned.graph.val (some a) none}
      (fun a => ¬ (state.assignment a).val<remaining.length+1) //
      standaloneValidHeaderSelfcoreReverseGuard
        (((selfcoreLiteralMLevelKey level).1 :: [(selfcoreLiteralMLevelKey level).2.1],
          (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
        (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
          (fun a => (state.assignment a).val<remaining.length+1))=true}

noncomputable def selfcoreLiteralNativeChainAdvance (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) : SelfcoreNativeChainState (remaining.length+1) := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  let returned := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val
  let vertices := subtypeListing (sumListing (subtypeListing (finListing (level.size+3)) (fun q => q≠child)) state.vertices)
    (fun a => a≠selfcoreNativeOneChildEntry child state.point r)
  let labels := selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val
  let mark : {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier // a≠selfcoreNativeOneChildEntry child state.point r} :=
    ⟨Sum.inr state.mark,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩
  exact ⟨_,vertices,_,mark,returned,fun a => Sum.elim choice.fst
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) (labels.backward a)⟩

noncomputable def SelfcoreLiteralNativeChainCode : (levels : List SelfcoreLiteralMLevel) →
    SelfcoreNativeChainState (levels.length+1) → Type
  | [],_state => Unit
  | level::remaining,state =>
    (choice : selfcoreLiteralNativeChainChoice level remaining state) ×
      SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice)
termination_by structural levels => levels

noncomputable def selfcoreLiteralNativeChainProduce : (levels : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (levels.length+1)) → SelfcoreLiteralNativeChainCode levels state → SelfcoreNativeChainState 1
  | [],state,_code => state
  | level::remaining,state,code =>
    selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
termination_by structural levels => levels

noncomputable def selfcoreLiteralFSChainStart {C : Type} (parts : Nat)
    (vertices : FiniteListing C) (point : C) (graph : FlatStrongGraph C point)
    (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin parts) : SelfcoreNativeChainState parts :=
  ⟨C,vertices,point,point,selfcoreLiteralFSTerminalReturnGraph vertices point graph selected nonempty,assignment⟩

noncomputable def selfcoreLiteralIsChainStart {Q : Type} (parts : Nat)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin parts) : SelfcoreNativeChainState parts := by
  let native := selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive
  let returned := selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices primitive
  let labels := selfcoreLiteralIsTerminalShooterLabels h child r childDifferent returnDifferent returnNotChild vertices primitive
  exact ⟨LevelReturnSurvivor Q r,subtypeListing vertices (fun a => a≠r),levelMarkedOldEntry native,
    ⟨child,Ne.symm returnNotChild⟩,returned,fun a => assignment (labels.backward a)⟩

noncomputable def selfcoreLiteralNativeChainOuterGraph
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    StrongRootedGraph (SelfcoreNativeOneChildCarrier (Fin (size+2)) ⟨1,by omega⟩
      (selfcoreLiteralNativeChainProduce levels state code).carrier)
      (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) (selfcoreLiteralNativeChainProduce levels state code).point ⟨0,by omega⟩) :=
  selfcoreIndependentCountedAGraph ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2))
    (selfcoreLiteralNativeChainProduce levels state code).vertices (selfcoreLiteralNativeChainProduce levels state code).point
    primitive (selfcoreLiteralNativeChainProduce levels state code).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix

theorem selfcore_literal_WHOLE_native_chain_final_rows_ALL_mandatory
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    ∀ a,((selfcoreLiteralNativeChainProduce levels state code).assignment a).val=0 := by
  intro a
  have bound := ((selfcoreLiteralNativeChainProduce levels state code).assignment a).isLt
  omega

theorem selfcore_literal_WHOLE_native_chain_outer_header_mark_distinct
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat) :
    (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark :
      SelfcoreNativeOneChildCarrier (Fin (size+2)) ⟨1,by omega⟩ (selfcoreLiteralNativeChainProduce levels state code).carrier)≠
      selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) (selfcoreLiteralNativeChainProduce levels state code).point ⟨0,by omega⟩ := by
  have different : (⟨0,by omega⟩ : Fin (size+2))≠⟨1,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 0=1 at values; omega
  simp only [selfcoreNativeOneChildEntry,dite_eq_right different]
  intro same; cases same

end ReducibleFlow.Formal

