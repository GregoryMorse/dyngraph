module
public import SelfcoreCountedPrimitiveQuotientRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcoreLiteralFSSeedData {C : Type} (point : C) (parts : Nat) :=
  (_graph : FlatStrongGraph C point) ×
    (selected : {selected : C → Prop // ∃ a,selected a}) ×
      ({a : C // selected.val a} → Fin parts)

noncomputable def SelfcoreOriginalFlatTaggedReturn {C : Type} (point : C) (parts : Nat) :=
  (returned : {returned : SelfcoreTowerReturnGraph C point //
    Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)}) ×
      ({a : C // returned.val.graph.val (some a) none} → Fin parts)

public theorem actualSelectedNonempty {C : Type} (point : C) (returned : SelfcoreTowerReturnGraph C point) :
    ∃ a,returned.graph.val (some a) none := by
  have path := returned.graph.property.1 (some point) none
  cases path with
  | @tail a _ walk edge =>
    cases a with
    | none => exact False.elim (returned.graph.property.2.1 none edge)
    | some a => exact ⟨a,edge⟩

public theorem actualWholeRelation {C : Type} (point : C) (returned : SelfcoreTowerReturnGraph C point) :
    entryReturnRelation (fun a b => returned.graph.val (some a) (some b)) point
      (fun a => returned.graph.val (some a) none)=returned.graph.val := by
  funext a b
  cases a with
  | none => cases b with
    | none => exact propext ⟨False.elim,returned.graph.property.2.1 none⟩
    | some b => exact propext (returned.returnRow b).symm
  | some a => cases b <;> rfl

public theorem portPrivate_SelfcoreLiteralFSSeedInverse_returnGraphEquality {C : Type} (point : C)
    (first second : SelfcoreTowerReturnGraph C point) (same : first.graph.val=second.graph.val) : first=second := by
  cases first with
  | mk fg fs fr =>
    cases second with
    | mk sg ss sr =>
      have graphs : fg=sg := Subtype.ext same
      cases graphs
      rfl

noncomputable def selfcoreLiteralFSSeedActualReturnLabels {C : Type} (vertices : FiniteListing C)
    (point : C) (parts : Nat) :
    LabelIso (SelfcoreLiteralFSSeedData point parts) (SelfcoreOriginalFlatTaggedReturn point parts) where
  forward := fun seed =>
    ⟨⟨selfcoreLiteralFSTerminalReturnGraph vertices point seed.fst seed.snd.fst.val seed.snd.fst.property,
      seed.fst.property.2.1⟩,seed.snd.snd⟩
  backward := fun original =>
    ⟨⟨(fun a b => original.fst.val.graph.val (some a) (some b)),original.fst.val.bodyStrong,
      original.fst.property,(fun a => original.fst.val.graph.property.2.1 (some a))⟩,
      ⟨⟨(fun a => original.fst.val.graph.val (some a) none),actualSelectedNonempty point original.fst.val⟩,original.snd⟩⟩
  left_inverse := by rintro ⟨graph,selected,assignment⟩; rfl
  right_inverse := by
    rintro ⟨⟨returned,flat⟩,assignment⟩
    apply Sigma.ext
    · apply Subtype.ext
      apply portPrivate_SelfcoreLiteralFSSeedInverse_returnGraphEquality
      exact actualWholeRelation point returned
    · rfl

theorem selfcore_literal_FS_seed_actual_return_BOTH_inverse_maps {C : Type}
    (vertices : FiniteListing C) (point : C) (parts : Nat) :
    (∀ seed,(selfcoreLiteralFSSeedActualReturnLabels vertices point parts).backward
      ((selfcoreLiteralFSSeedActualReturnLabels vertices point parts).forward seed)=seed) ∧
    (∀ original,(selfcoreLiteralFSSeedActualReturnLabels vertices point parts).forward
      ((selfcoreLiteralFSSeedActualReturnLabels vertices point parts).backward original)=original) :=
  ⟨(selfcoreLiteralFSSeedActualReturnLabels vertices point parts).left_inverse,
    (selfcoreLiteralFSSeedActualReturnLabels vertices point parts).right_inverse⟩

theorem selfcore_literal_FS_seed_actual_extraction_ALL_body_graph_and_shooter_cells {C : Type}
    (vertices : FiniteListing C) (point : C) (parts : Nat)
    (original : SelfcoreOriginalFlatTaggedReturn point parts) :
    ((selfcoreLiteralFSSeedActualReturnLabels vertices point parts).backward original).fst.val=
      (fun a b => original.fst.val.graph.val (some a) (some b)) ∧
    ((selfcoreLiteralFSSeedActualReturnLabels vertices point parts).backward original).snd.fst.val=
      (fun a => original.fst.val.graph.val (some a) none) := ⟨rfl,rfl⟩

theorem selfcore_literal_FS_seed_actual_extraction_ALL_literal_assignment_getters {C : Type}
    (vertices : FiniteListing C) (point : C) (parts : Nat)
    (original : SelfcoreOriginalFlatTaggedReturn point parts)
    (source : {a : C // original.fst.val.graph.val (some a) none}) :
    ((selfcoreLiteralFSSeedActualReturnLabels vertices point parts).backward original).snd.snd source=original.snd source := rfl

end ReducibleFlow.Formal

