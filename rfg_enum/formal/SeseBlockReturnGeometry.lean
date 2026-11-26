module
public import SeseLabeledCompositionCounts

@[expose] public section

/-! A literal block's base is everywhere valid, and its fresh return forces
the designated exit to be the unique exit of its actual proper atom. The
header-parent case is retained as the singleton root atom. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_fixed_header_base_everywhere (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) : ∀ root, T1T2Collapse block.val.1 root := by
  intro root
  exact (finite_collapse_iff_hu vertices.elements vertices.complete (block.property.2.1 root)).mpr
    (hu_injective_pullback some (fun _ _ same => Option.some.inj same)
      (fun _ _ edge => edge) (collapse_hu (block.property.2.2 (some root))))

theorem sese_return_deleted_fresh_sink (relation : V → V → Prop) (exit h : V) :
    ∀ v, ¬ deleteVertex (attachReturn relation exit h) (some h) none v := by
  intro v edge
  cases v with
  | none => exact edge.2.2
  | some v => exact edge.2.1 (congrArg some edge.2.2)

theorem sese_return_deleted_scc_iff (relation : V → V → Prop) (exit h a b : V) :
    SameSCC (deleteVertex (attachReturn relation exit h) (some h)) (some a) (some b) ↔
      SameSCC (deleteVertex relation h) a b := by
  constructor
  · intro same
    exact ⟨attach_deleted_root_old_projection same.1, attach_deleted_root_old_projection same.2⟩
  · intro same
    have lift : ∀ x y, deleteVertex relation h x y →
        deleteVertex (attachReturn relation exit h) (some h) (some x) (some y) :=
      fun _ _ edge => ⟨(fun equal => edge.1 (Option.some.inj equal)),
        (fun equal => edge.2.1 (Option.some.inj equal)), edge.2.2⟩
    exact ⟨reach_map some lift same.1, reach_map some lift same.2⟩

theorem sese_return_attachment_canonical_exit {relation : V → V → Prop} (h exit : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong relation) (everywhere : ∀ root, T1T2Collapse relation root)
    (returned : ∀ root, T1T2Collapse (attachReturn relation exit h) root) :
    exit = (rootSeseInterface h vertices complete strong everywhere).exit (componentOf (deleteVertex relation h) exit) := by
  let ports := rootSeseInterface h vertices complete strong everywhere
  by_cases root : exit = h
  · subst exit
    exact (deleted_root_component_singleton
      (sameSCC_symm (component_eq_iff.mp (ports.exitFiber (componentOf (deleteVertex relation h) h))))).symm
  · let region := DeletedSCC relation h exit
    obtain ⟨a, member, b, outside, edge⟩ := strong_region_has_exit strong
      (show region exit from ⟨root, sameSCC_refl _ exit⟩) (fun atRoot => atRoot.1 rfl)
    let augmented := attachReturn relation exit h
    let augmentedRegion := DeletedSCC augmented (some h) (some exit)
    have oldMember : augmentedRegion (some a) :=
      ⟨(fun equal => member.1 (Option.some.inj equal)),
        (sese_return_deleted_scc_iff relation exit h exit a).mpr member.2⟩
    have oldOutside : ¬ augmentedRegion (some b) := by
      intro inside
      exact outside ⟨(fun equal => inside.1 (congrArg some equal)),
        (sese_return_deleted_scc_iff relation exit h exit b).mp inside.2⟩
    have freshOutside : ¬ augmentedRegion none := by
      intro inside
      have impossible := reach_from_sink_eq (sese_return_deleted_fresh_sink relation exit h) inside.2.2
      cases impossible
    obtain ⟨unique, _, same⟩ := top_block_unique_exit (attachReturnVertices vertices)
      (attach_return_vertices_complete vertices complete) (attach_return_strong strong) returned
      (show some exit ≠ some h from fun equal => root (Option.some.inj equal))
    have first := same (some exit) ⟨⟨(fun equal => root (Option.some.inj equal)),
      sameSCC_refl _ (some exit)⟩, none, freshOutside, rfl⟩
    have second := same (some a) ⟨oldMember, some b, oldOutside, edge⟩
    have exitSame : exit = a := Option.some.inj (first.trans second.symm)
    have crossing : componentOf (deleteVertex relation h) a ≠ componentOf (deleteVertex relation h) b :=
      fun equal => outside ((deleted_class_iff_component root).mpr
        ((component_eq_iff.mpr member.2).trans equal))
    exact exitSame.trans ((ports.exits a b crossing edge).trans
      (congrArg ports.exit (component_eq_iff.mpr member.2)).symm)

noncomputable def seseFixedHeaderBlockBaseGraph (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) : RootSubsetGraph V (fun _ => True) :=
  ⟨block.val.1, block.property.2.1, block.property.1,
    (fun root _ => sese_fixed_header_base_everywhere vertices block root)⟩

noncomputable def seseFixedHeaderBlockBaseAssembly (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) : SeseNormalizedAssembly V h :=
  extractSeseNormalizedAssembly vertices h (seseFixedHeaderBlockBaseGraph vertices block)

theorem sese_block_base_assembly_reconstruction (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    seseNormalizedRelation (seseFixedHeaderBlockBaseAssembly vertices block) = block.val.1 :=
  congrArg Subtype.val (sese_normalized_compile_extract vertices h (seseFixedHeaderBlockBaseGraph vertices block))

theorem sese_block_normalized_exit (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    block.val.2 = ((seseFixedHeaderBlockBaseAssembly vertices block).snd.val.2.1
      (sesePartitionLabel (seseFixedHeaderBlockBaseAssembly vertices block).fst block.val.2)).val := by
  let strong := block.property.2.1
  let everywhere := sese_fixed_header_base_everywhere vertices block
  change block.val.2 = (rootSeseInterface h vertices.elements vertices.complete strong everywhere).exit
    (componentOf (deleteVertex block.val.1 h)
      ((everywhereRootSesePartition h vertices.elements vertices.complete strong everywhere).owner block.val.2))
  rw [sese_canonical_owner_component]
  exact sese_return_attachment_canonical_exit h block.val.2 vertices.elements vertices.complete
    strong everywhere block.property.2.2

end ReducibleFlow.Formal

