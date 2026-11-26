module
public import SelfcoreWholeChainOriginalBodyRecovery

@[expose] public section

/-! Canonical child extraction in the ORIGINAL physical body hierarchy.
Body header validity is derived from the genuine return graph; the child
certificate uses its actual ambient entry, not a local placeholder. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_genuine_return_body_original_header_HU
    {C : Type u} (root : C) (returned : SelfcoreTowerReturnGraph C root) :
    HUreducible (fun a b => returned.graph.val (some a) (some b)) root := by
  obtain ⟨F,included,acyclic,back⟩ := collapse_hu returned.graph.property.2.2
  refine ⟨fun a b => F (some a) (some b),?_,?_,?_⟩
  · exact fun a b edge => included (some a) (some b) edge
  · intro a b edge path
    exact acyclic (some a) (some b) edge (reach_map some (fun _ _ edge => edge) path)
  · intro a b edge absent
    rcases back (some a) (some b) edge absent with rootEq | targetEq | blocked
    · exact Or.inl (Option.some.inj rootEq)
    · exact Or.inr (Or.inl (Option.some.inj targetEq))
    · refine Or.inr (Or.inr (fun path => blocked ?_))
      exact reach_map some (fun x y edge =>
        ⟨fun same => edge.1 (Option.some.inj same),
         fun same => edge.2.1 (Option.some.inj same),edge.2.2⟩) path

theorem selfcore_genuine_return_body_original_hierarchy
    {C : Type u} (vertices : FiniteListing C) (root : C) (returned : SelfcoreTowerReturnGraph C root) :
    EntryHierarchy (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root := by
  apply hu_has_hierarchy_bounded vertices.elements vertices.complete vertices.elements.length vertices.elements
    (fun _ => True) root (Nat.le_refl _) (fun a _ => vertices.complete a) trivial
  · intro _ _ outside _ _; exact False.elim (outside trivial)
  · intro a _; simpa only [inside_true_eq] using returned.bodyStrong root a
  · simpa only [inside_true_eq] using selfcore_genuine_return_body_original_header_HU root returned

theorem selfcore_literal_native_chain_advance_actual_child_ambient_entry
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  ∀ a b, ¬ ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True)
      next.point (embed state.point) a →
    ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True)
      next.point (embed state.point) b → next.returned.graph.val (some a) (some b) → b=embed state.point := by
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

  have recovered := selfcore_counted_M_remaining_body_canonical_child_and_entry
    h child r childDifferent returnDifferent returnNotChild (finListing (level.size+3)) state.vertices state.point
    level.graph state.returned (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    accepted choice.snd.val
  have ports :
      ∀ a b, selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) a.val≠⟨1,by omega⟩ →
        selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) b.val=⟨1,by omega⟩ →
        (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) (some b) →
        b=selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point := by
    simpa only [selfcoreLiteralNativeChainAdvance,selfcoreNativeOneChildEntry,dite_true,
      selfcoreLiteralNativeChainOldEmbedding,h,child,r] using recovered.2
  intro next embed a b outside inside edge
  exact ports a b
    (fun member => outside ((selfcore_literal_native_chain_advance_canonical_child_labels level remaining state choice a).mpr member))
    ((selfcore_literal_native_chain_advance_canonical_child_labels level remaining state choice b).mp inside) edge

theorem selfcore_literal_native_chain_advance_canonical_child_ORIGINAL_hierarchy_node
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  HierarchyDescent (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True) next.point
    (ChildRegion (fun x y => next.returned.graph.val (some x) (some y)) (fun _ => True) next.point (embed state.point))
    (embed state.point) := by
  intro next embed
  let E := fun x y => next.returned.graph.val (some x) (some y)
  let child := ChildRegion E (fun _ => True) next.point (embed state.point)
  have member : child (embed state.point) :=
    (selfcore_literal_native_chain_advance_canonical_child_unique_old level remaining state choice (embed state.point)).mpr
      ⟨state.point,rfl,fun other same => by
        have values := congrArg Subtype.val same
        change Sum.inr state.point=Sum.inr other at values
        exact (Sum.inr.inj values).symm⟩
  have different : embed state.point≠next.point := fun same => member.2.1 same
  have hierarchy := selfcore_genuine_return_body_original_hierarchy next.vertices next.point next.returned
  cases hierarchy with
  | node rootIn ambient headers headersIn children =>
    have certificate := children (embed state.point) trivial different
    have chosenIn := headersIn (embed state.point) trivial different
    have same := common_entry_unique (E := E) (S := child) (root := next.point)
      (d := embed state.point) (e := headers (embed state.point))
      (fun inside => inside.2.1 rfl) member (next.returned.bodyStrong next.point (embed state.point))
      (selfcore_literal_native_chain_advance_actual_child_ambient_entry level remaining state choice)
      (entry_from_child certificate)
    rw [← same] at certificate
    exact .child .self trivial different member certificate

end ReducibleFlow.Formal

