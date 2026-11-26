module
public import SelfcoreLiteralFSSeedInverse

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public def survivorBodyIso {C : Type} (E : Option C → Option C → Prop) :
    GraphIso (fun a b => E (some a) (some b)) (inducedRelation E (fun a => a≠none)) where
  forward := fun a => ⟨some a,by intro same; cases same⟩
  backward := by
    intro a
    rcases a with ⟨a,proper⟩
    cases a with
    | none => exact False.elim (proper rfl)
    | some a => exact a
  left_inverse := fun _ => rfl
  right_inverse := by
    intro a
    rcases a with ⟨a,proper⟩
    cases a with
    | none => exact False.elim (proper rfl)
    | some a => rfl
  edge_iff := fun _ _ => Iff.rfl

public theorem returnBodyFlatFullFlat {C : Type} (point : C) (returned : SelfcoreTowerReturnGraph C point)
    (flat : Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)) :
    Acyclic (deleteVertex returned.graph.val (some point)) := by
  have deleted : deleteVertex returned.graph.val (some point)=
      freshSinkRelation (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)
        (fun a => a≠point ∧ returned.graph.val (some a) none) := by
    funext a b
    cases a with
    | none => cases b with
      | none => exact propext ⟨fun edge => returned.graph.property.2.1 none edge.2.2,False.elim⟩
      | some b =>
        apply propext
        constructor
        · intro edge
          exact False.elim (edge.2.1 (congrArg some ((returned.returnRow b).mp edge.2.2)))
        · exact False.elim
    | some a => cases b <;> simp [deleteVertex,freshSinkRelation,Option.some.injEq]
  rw [deleted]
  exact fresh_sink_acyclic flat _

noncomputable def SelfcoreLiteralIsSeedData {C : Type} (point mark : C) (parts : Nat) :=
  (graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none) ×
    ({a : Option C // graph.val.val.val a none} → Fin parts)

noncomputable def SelfcoreOriginalIsTaggedReturn {C : Type} (point mark : C) (parts : Nat) :=
  (returned : {returned : SelfcoreTowerReturnGraph C point //
    Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point) ∧
      T1T2Collapse returned.graph.val (some mark)}) ×
    ({a : C // returned.val.graph.val (some a) none} → Fin parts)

public theorem isBodyFlat {C : Type} (point mark : C)
    (graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none) :
    Acyclic (deleteVertex (fun a b => graph.val.val.val (some a) (some b)) point) := by
  intro a b edge back
  apply graph.val.val.property.2.1 (some a) (some b)
    ⟨fun same => edge.1 (Option.some.inj same),fun same => edge.2.1 (Option.some.inj same),edge.2.2⟩
  exact reach_map some (fun _ _ arc => ⟨fun same => arc.1 (Option.some.inj same),fun same => arc.2.1 (Option.some.inj same),arc.2.2⟩) back

public noncomputable def isActualReturn {C : Type} (vertices : FiniteListing C) (point mark : C) (different : mark≠point)
    (graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none) : SelfcoreTowerReturnGraph C point := by
  let native := selfcorePrimitiveMNativeLevel (some point) (some mark) none
    (fun same => different (Option.some.inj same)) (by intro same; cases same) (by intro same; cases same) graph
  have bodyStrong := graph_iso_strong (survivorBodyIso graph.val.val.val).symm graph.property.2
  have header : T1T2Collapse graph.val.val.val (some point) :=
    (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete
      (graph.val.val.property.1 (some point))).mpr (flat_root_hu graph.val.val.property.2.1)
  exact ⟨⟨graph.val.val.val,graph.val.val.property.1,graph.val.val.property.2.2,header⟩,bodyStrong,
    fun a => ((native.property.physical none rfl).2 (some a)).trans ⟨Option.some.inj,congrArg some⟩⟩

noncomputable def selfcoreLiteralIsSeedActualReturnLabels {C : Type} (vertices : FiniteListing C)
    (point mark : C) (different : mark≠point) (parts : Nat) :
    LabelIso (SelfcoreLiteralIsSeedData point mark parts) (SelfcoreOriginalIsTaggedReturn point mark parts) where
  forward := fun seed =>
    ⟨⟨isActualReturn vertices point mark different seed.fst,⟨isBodyFlat point mark seed.fst,seed.fst.val.property⟩⟩,
      fun source => seed.snd ⟨some source.val,source.property⟩⟩
  backward := by
    intro original
    let returned := original.fst.val
    let graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none :=
      ⟨⟨⟨returned.graph.val,returned.graph.property.1,
        returnBodyFlatFullFlat point returned original.fst.property.1,returned.graph.property.2.1⟩,
        original.fst.property.2⟩,⟨(by
        intro a edge
        cases a with
        | none => exact False.elim (returned.graph.property.2.1 none edge)
        | some a => exact congrArg some ((returned.returnRow a).mp edge)),
        graph_iso_strong (survivorBodyIso returned.graph.val) returned.bodyStrong⟩⟩
    refine ⟨graph,?_⟩
    intro source
    rcases source with ⟨a,edge⟩
    cases a with
    | none => exact False.elim (returned.graph.property.2.1 none edge)
    | some a => exact original.snd ⟨a,edge⟩
  left_inverse := by
    rintro ⟨graph,assignment⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext source
      rcases source with ⟨a,edge⟩
      cases a with
      | none => exact False.elim (graph.val.val.property.2.2 none edge)
      | some a => rfl
  right_inverse := by
    rintro ⟨⟨returned,flat,valid⟩,assignment⟩
    apply Sigma.ext
    · rfl
    · rfl

theorem selfcore_literal_Is_seed_actual_return_BOTH_inverse_maps {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point) (parts : Nat) :
    (∀ seed,(selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).backward
      ((selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).forward seed)=seed) ∧
    (∀ original,(selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).forward
      ((selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).backward original)=original) :=
  ⟨(selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).left_inverse,
    (selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).right_inverse⟩

theorem selfcore_literal_Is_seed_actual_extraction_ENTIRE_original_graph {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point) (parts : Nat)
    (original : SelfcoreOriginalIsTaggedReturn point mark parts) :
    ((selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).backward original).fst.val.val.val=
      original.fst.val.graph.val := rfl

theorem selfcore_literal_Is_seed_actual_extraction_ALL_literal_assignment_getters {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point) (parts : Nat)
    (original : SelfcoreOriginalIsTaggedReturn point mark parts)
    (source : {a : C // original.fst.val.graph.val (some a) none}) :
    ((selfcoreLiteralIsSeedActualReturnLabels vertices point mark different parts).backward original).snd
      ⟨some source.val,source.property⟩=original.snd source := rfl

noncomputable def selfcoreLiteralIsNativeSeedOriginalGraphIso {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point)
    (graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none) :
    GraphIso (selfcoreLiteralIsTerminalReturnGraph (some point) (some mark) none
      (fun same => different (Option.some.inj same)) (by intro same; cases same) (by intro same; cases same)
      (optionListing vertices) graph).graph.val graph.val.val.val :=
  (levelMarkedReturnGraphIso (selfcorePrimitiveMNativeLevel (some point) (some mark) none
    (fun same => different (Option.some.inj same)) (by intro same; cases same) (by intro same; cases same) graph)).symm

theorem selfcore_literal_Is_native_seed_original_ALL_physical_coordinates {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point)
    (graph : FlatMarkedWholeIsGraph (Option C) (some point) (some mark) none) :
    (selfcoreLiteralIsNativeSeedOriginalGraphIso vertices point mark different graph).forward none=none ∧
    ∀ a : LevelReturnSurvivor (Option C) none,
      (selfcoreLiteralIsNativeSeedOriginalGraphIso vertices point mark different graph).forward (some a)=a.val :=
  ⟨rfl,fun _ => rfl⟩

end ReducibleFlow.Formal


