module
public import SelfcoreLiteralContextualReversePeel
public import SelfcoreLiteralTerminalInnermostFatRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_native_chain_parts_cast_actual_flat_and_fat
    {first second : Nat} (sizes : first=second) (state : SelfcoreNativeChainState first) :
    (Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point) ∧
      ∃ a : state.carrier,a≠state.mark) ↔
    (Acyclic (deleteVertex
      (fun a b => (selfcoreNativeChainPartsCast sizes state).returned.graph.val (some a) (some b))
      (selfcoreNativeChainPartsCast sizes state).point) ∧
      ∃ a : (selfcoreNativeChainPartsCast sizes state).carrier,a≠(selfcoreNativeChainPartsCast sizes state).mark) := by
  cases sizes
  exact Iff.rfl

noncomputable def selfcoreNativeChainTaggedBodyGraphIso {parts : Nat}
    {first second : SelfcoreNativeChainState parts} (iso : SelfcoreNativeChainStateIso first second) :
    GraphIso (fun a b => first.returned.graph.val (some a) (some b))
      (fun a b => second.returned.graph.val (some a) (some b)) := by
  let labels := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  have edges := iso.graph.edge_iff (some a) (some b)
  rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates,
    selfcore_return_iso_WHOLE_body_ALL_forward_coordinates] at edges
  exact edges

theorem selfcore_native_chain_tagged_iso_actual_body_flat_iff {parts : Nat}
    {first second : SelfcoreNativeChainState parts} (iso : SelfcoreNativeChainStateIso first second) :
    Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point) ↔
      Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point) := by
  let body := selfcoreNativeChainTaggedBodyGraphIso iso
  have root : body.forward first.point=second.point :=
    Option.some.inj ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh first.point).symm.trans iso.root)
  have backRoot : body.backward second.point=first.point :=
    (congrArg body.backward root).symm.trans (body.left_inverse first.point)
  constructor
  · intro flat
    have moved := graph_iso_acyclic (body.deleted first.point) flat
    rw [root] at moved
    exact moved
  · intro flat
    have moved := graph_iso_acyclic (body.symm.deleted second.point) flat
    change Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) (body.backward second.point)) at moved
    rw [backRoot] at moved
    exact moved

theorem selfcore_literal_actual_advance_preserves_fat
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : selfcoreLiteralNativeChainChoice level remaining state)
    (fat : ∃ a : state.carrier,a≠state.mark) :
    ∃ a : (selfcoreLiteralNativeChainAdvance level remaining state code).carrier,
      a≠(selfcoreLiteralNativeChainAdvance level remaining state code).mark := by
  obtain ⟨a,different⟩ := fat
  refine ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state code a,?_⟩
  intro same
  have physical := congrArg Subtype.val same
  change Sum.inr a=Sum.inr state.mark at physical
  exact different (Sum.inr.inj physical)

theorem selfcore_literal_prefix_actual_producer_preserves_fat
    (front suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode front suffix state)
    (fat : ∃ a : state.carrier,a≠state.mark) :
    ∃ a : (selfcoreLiteralNativePrefixProduce front suffix state code).carrier,
      a≠(selfcoreLiteralNativePrefixProduce front suffix state code).mark := by
  induction front with
  | nil => exact fat
  | cons head remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance head (remaining++suffix) state code.fst) code.snd
      (selfcore_literal_actual_advance_preserves_fat head (remaining++suffix) state code.fst fat)

theorem selfcore_literal_actual_fat_advance_body_not_flat
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : selfcoreLiteralNativeChainChoice level remaining state)
    (fat : ∃ a : state.carrier,a≠state.mark) :
    ¬ Acyclic (deleteVertex
      (fun a b => (selfcoreLiteralNativeChainAdvance level remaining state code).returned.graph.val (some a) (some b))
      (selfcoreLiteralNativeChainAdvance level remaining state code).point) := by
  intro flat
  let child := selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state code
  let place := fun a : state.carrier => (child.forward a).val
  have paths : ∀ a b : state.carrier,Reach (deleteVertex
      (fun x y => (selfcoreLiteralNativeChainAdvance level remaining state code).returned.graph.val (some x) (some y))
      (selfcoreLiteralNativeChainAdvance level remaining state code).point) (place a) (place b) := by
    intro a b
    apply reach_map place _ (state.returned.bodyStrong a b)
    intro x y edge
    exact ⟨(child.forward x).property.2.1,(child.forward y).property.2.1,(child.edge_iff x y).mp edge⟩
  obtain ⟨a,different⟩ := fat
  have same := acyclic_reach_antisymm flat (paths a state.mark) (paths state.mark a)
  exact different (iso_injective child (Subtype.ext same))

theorem selfcore_literal_nonempty_prefix_actual_body_not_flat
    (front suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode front suffix state)
    (fat : ∃ a : state.carrier,a≠state.mark) (nonempty : front≠[]) :
    ¬ Acyclic (deleteVertex
      (fun a b => (selfcoreLiteralNativePrefixProduce front suffix state code).returned.graph.val (some a) (some b))
      (selfcoreLiteralNativePrefixProduce front suffix state code).point) := by
  induction front with
  | nil => exact False.elim (nonempty rfl)
  | cons head remaining ih =>
    by_cases empty : remaining=[]
    · subst remaining
      exact selfcore_literal_actual_fat_advance_body_not_flat head suffix state code.fst fat
    · exact ih (selfcoreLiteralNativeChainAdvance head (remaining++suffix) state code.fst) code.snd
        (selfcore_literal_actual_advance_preserves_fat head (remaining++suffix) state code.fst fat) empty

theorem selfcore_literal_contextual_prefix_actual_body_flat_iff_empty
    (front suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode front suffix state)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) :
    Acyclic (deleteVertex
      (fun a b => (selfcoreLiteralNativePrefixProduce front suffix state code).returned.graph.val (some a) (some b))
      (selfcoreLiteralNativePrefixProduce front suffix state code).point) ↔ front=[] := by
  constructor
  · intro actual
    by_cases empty : front=[]
    · exact empty
    · exact False.elim (selfcore_literal_nonempty_prefix_actual_body_not_flat front suffix state code fat empty actual)
  · intro empty
    subst front
    exact flat

theorem selfcore_literal_distinct_suffix_contextual_terminal_boundary_recovered
    (firstFront secondFront firstSuffix secondSuffix : List SelfcoreLiteralMLevel)
    (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame)
    (firstState : SelfcoreNativeChainState ((firstFront++firstSuffix).length+1))
    (secondState : SelfcoreNativeChainState ((secondFront++secondSuffix).length+1))
    (first : SelfcoreLiteralNativePrefixCode firstFront firstSuffix firstState)
    (second : SelfcoreLiteralNativePrefixCode secondFront secondSuffix secondState)
    (firstFlat : Acyclic (deleteVertex (fun a b => firstState.returned.graph.val (some a) (some b)) firstState.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => secondState.returned.graph.val (some a) (some b)) secondState.point))
    (firstFat : ∃ a : firstState.carrier,a≠firstState.mark)
    (secondFat : ∃ a : secondState.carrier,a≠secondState.mark)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativePrefixProduce firstFront firstSuffix firstState first)
      (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule
        (selfcoreLiteralNativePrefixProduce secondFront secondSuffix secondState second))) :
    firstFront=[] ↔ secondFront=[] :=
  (selfcore_literal_contextual_prefix_actual_body_flat_iff_empty firstFront firstSuffix firstState first firstFlat firstFat).symm.trans
    ((selfcore_native_chain_tagged_iso_actual_body_flat_iff iso).trans
      (selfcore_literal_contextual_prefix_actual_body_flat_iff_empty secondFront secondSuffix secondState second secondFlat secondFat))

end ReducibleFlow.Formal

