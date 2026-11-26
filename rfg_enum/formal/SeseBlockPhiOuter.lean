module
public import SeseBlockReturnGeometry

@[expose] public section

/-! The actual Phi outer object of a literal SESE block. Return attachment
commutes with its graph quotient, including an attachment at the header. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_attach_return_quotient (relation : V → V → Prop) (label : V → Q) (exit h : V) :
    quotientRelation (attachReturn relation exit h) (Option.map label) =
      attachReturn (quotientRelation relation label) (label exit) (label h) := by
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨fun edge => edge.1 rfl, False.elim⟩
    | some b =>
      constructor
      · rintro ⟨_, x, y, first, second, edge⟩
        cases x with
        | some x => cases first
        | none =>
          cases y with
          | none => cases second
          | some y => exact (Option.some.inj second).symm.trans (congrArg label edge)
      · intro equal
        subst b
        exact ⟨(by intro same; cases same), none, some h, rfl, rfl, rfl⟩
  | some a =>
    cases b with
    | none =>
      constructor
      · rintro ⟨_, x, y, first, second, edge⟩
        cases y with
        | some y => cases second
        | none =>
          cases x with
          | none => cases first
          | some x => exact (Option.some.inj first).symm.trans (congrArg label edge)
      · intro equal
        subst a
        exact ⟨(by intro same; cases same), some exit, none, rfl, rfl, rfl⟩
    | some b =>
      constructor
      · rintro ⟨different, x, y, first, second, edge⟩
        cases x with
        | none => cases first
        | some x =>
          cases y with
          | none => cases second
          | some y => exact ⟨(fun same => different (congrArg some same)), x, y,
              Option.some.inj first, Option.some.inj second, edge⟩
      · rintro ⟨different, x, y, first, second, edge⟩
        exact ⟨(fun same => different (Option.some.inj same)), some x, some y,
          congrArg some first, congrArg some second, edge⟩

theorem sese_attach_return_fibers {relation : V → V → Prop} {label : V → Q} {exit h : V}
    (fibers : StrongFibers relation label) :
    StrongFibers (attachReturn relation exit h) (Option.map label) := by
  intro a b same
  cases a with
  | none =>
    cases b with
    | none => exact Reach.refl
    | some b => cases same
  | some a =>
    cases b with
    | none => cases same
    | some b =>
      exact reach_map some (fun x y edge => ⟨congrArg some edge.1, congrArg some edge.2.1, edge.2.2⟩)
        (fibers a b (Option.some.inj same))

theorem sese_return_quotient_everywhere {relation : V → V → Prop} {label : V → Q} {exit h : V}
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (onto : ∀ q, ∃ x, label x = q) (fibers : StrongFibers relation label)
    (strong : Strong relation) (returned : ∀ root, T1T2Collapse (attachReturn relation exit h) root) :
    ∀ root, T1T2Collapse (attachReturn (quotientRelation relation label) (label exit) (label h)) root := by
  have ontoOption : ∀ q : Option Q, ∃ x : Option V, Option.map label x = q := by
    intro q
    cases q with
    | none => exact ⟨none, rfl⟩
    | some q =>
      obtain ⟨x, image⟩ := onto q
      exact ⟨some x, congrArg some image⟩
  intro root
  obtain ⟨x, image⟩ := ontoOption root
  have valid := quotient_reducible (attachReturnVertices vertices)
    (attach_return_vertices_complete vertices complete) ontoOption (sese_attach_return_fibers fibers)
    (attach_return_strong strong x) (returned x)
  rw [image, sese_attach_return_quotient] at valid
  exact valid

noncomputable def seseBlockPhiOuterPair (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    FlatReturnPair (SesePartitionAtom (seseFixedHeaderBlockBaseAssembly vertices block).fst)
      (sesePartitionRoot (seseFixedHeaderBlockBaseAssembly vertices block).fst) := by
  let data := seseFixedHeaderBlockBaseAssembly vertices block
  let label := sesePartitionLabel data.fst
  refine ⟨(data.snd.val.2.2, label block.val.2), ?_⟩
  change ∀ root, T1T2Collapse (attachReturn (quotientRelation block.val.1 label)
    (label block.val.2) (sesePartitionRoot data.fst)) root
  rw [← sese_partition_label_root data.fst]
  exact sese_return_quotient_everywhere vertices.elements vertices.complete
    (fun q => ⟨q.val, sese_partition_entry_label data.fst q⟩)
    (sese_canonical_atom_fibers h vertices.elements vertices.complete block.property.2.1
      (sese_fixed_header_base_everywhere vertices block)) block.property.2.1 block.property.2.2

noncomputable def seseBlockPhiOuterReturn (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    ReturnLeafGraph (SesePartitionAtom (seseFixedHeaderBlockBaseAssembly vertices block).fst)
      (sesePartitionRoot (seseFixedHeaderBlockBaseAssembly vertices block).fst) :=
  returnPairToLeaf (seseBlockPhiOuterPair vertices block)

theorem sese_block_phi_outer_feeder (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    returnLeafEntry (seseBlockPhiOuterReturn vertices block) =
      sesePartitionLabel (seseFixedHeaderBlockBaseAssembly vertices block).fst block.val.2 := by
  have spec := return_leaf_entry_spec (seseBlockPhiOuterReturn vertices block)
    (some (sesePartitionLabel (seseFixedHeaderBlockBaseAssembly vertices block).fst block.val.2))
  have edge : (seseBlockPhiOuterReturn vertices block).val
      (some (sesePartitionLabel (seseFixedHeaderBlockBaseAssembly vertices block).fst block.val.2)) none := rfl
  exact (Option.some.inj (spec.mp edge)).symm

theorem sese_block_exit_from_phi_feeder (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    block.val.2 = ((seseFixedHeaderBlockBaseAssembly vertices block).snd.val.2.1
      (returnLeafEntry (seseBlockPhiOuterReturn vertices block))).val := by
  rw [sese_block_phi_outer_feeder]
  exact sese_block_normalized_exit vertices block

theorem sese_block_phi_header_parent_iff (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    returnLeafEntry (seseBlockPhiOuterReturn vertices block) =
      sesePartitionRoot (seseFixedHeaderBlockBaseAssembly vertices block).fst ↔ block.val.2 = h := by
  rw [sese_block_phi_outer_feeder]
  constructor
  · intro equal
    exact sese_partition_root_fiber _ _ (equal.trans (sese_partition_label_root _).symm)
  · intro equal
    rw [equal, sese_partition_label_root]

end ReducibleFlow.Formal

