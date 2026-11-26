module
public import LevelMarkedDecorationFamilies

@[expose] public section

/-! Independently specified decorations yield the actual marked-flat
graph family, with physical-return deletion proved in both positions. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {W : Type v}

theorem graph_iso_surviving_strong_pullback {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (r : V)
    (strong : Strong (inducedRelation F (fun w => w ≠ iso.forward r))) :
    Strong (inducedRelation E (fun v => v ≠ r)) := by
  intro a b
  have atA : iso.forward a.val ≠ iso.forward r := fun same => a.property (iso_injective iso same)
  have atB : iso.forward b.val ≠ iso.forward r := fun same => b.property (iso_injective iso same)
  have path := (reach_induced_iff (⟨iso.forward a.val, atA⟩ : {w : W // w ≠ iso.forward r})
    ⟨iso.forward b.val, atB⟩).mp (strong ⟨iso.forward a.val, atA⟩ ⟨iso.forward b.val, atB⟩)
  have mapped : Reach (inside E (fun v => v ≠ r)) (iso.backward (iso.forward a.val))
      (iso.backward (iso.forward b.val)) :=
    reach_map iso.backward (fun p q edge =>
      ⟨fun same => edge.1 ((iso.right_inverse p).symm.trans (congrArg iso.forward same)),
        fun same => edge.2.1 ((iso.right_inverse q).symm.trans (congrArg iso.forward same)),
        (iso.symm.edge_iff p q).mp edge.2.2⟩) path
  apply (reach_induced_iff a b).mpr
  simpa only [iso.left_inverse] using mapped

variable {h : V}

theorem level_partial_encode_none_iff (partition : LevelPartialPartition V h) (a : V) :
    levelPartialGraftEncode partition a = none ↔ a = h := by
  constructor
  · intro same
    have decoded := congrArg (levelPartialGraftDecode partition) same
    rw [level_partial_graft_decode_encode] at decoded
    exact decoded
  · intro same
    subst a
    exact level_partial_graft_encode_root partition

theorem level_marked_decoration_physical (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
    (r : V) (returned : ret = some r) :
    Strong (inducedRelation (levelPartialGraftRelation partition data) (fun v => v ≠ r)) ∧
      (∀ v, levelPartialGraftRelation partition data r v ↔ v = h) := by
  let cones := levelPartialRootListing listing partition
  let frees := levelPartialFreeListing listing partition
  let allowed := levelGraftAllowedRoots data (fun _ a => seeds a.val)
  have proper := spec.properReturn r returned
  cases owner : partition.owner r with
  | none =>
      let f : LevelPartialFree partition := ⟨r, Ne.symm proper.1, owner⟩
      have flag : levelPartialAssemblyReturn partition ret = some f := by
        rw [returned]
        exact level_partial_return_flag_free partition r f.property
      have assembly : LevelAssemblySpec data.assembly allowed (some f) := by
        have checked := spec.assembly
        rw [flag] at checked
        exact checked
      have escape : LevelFreeEscapeRule cones frees data.assembly (some f) data.freeEscape := by
        have checked := spec.freeEscape
        rw [flag] at checked
        exact checked
      have image : levelPartialGraftEncode partition r = levelGraftFreeVertex f :=
        level_partial_graft_encode_free partition f
      refine ⟨?_, ?_⟩
      · apply graph_iso_surviving_strong_pullback (levelPartialGraftIso partition data) r
        change Strong (inducedRelation (levelGraftRelation data)
          (fun a => a ≠ levelPartialGraftEncode partition r))
        rw [image]
        exact level_graft_free_return_old_strong cones frees data spec.contents allowed f assembly escape
      · intro v
        change levelGraftRelation data (levelPartialGraftEncode partition r) (levelPartialGraftEncode partition v) ↔ _
        rw [image, level_graft_free_return_only_entry cones frees data allowed f assembly escape]
        exact level_partial_encode_none_iff partition v
  | some c =>
      let d : LevelPartialRoot partition := ⟨c, (partition.assigned r c owner).2⟩
      let a : LevelPartialFiber partition d := ⟨r, owner⟩
      obtain ⟨focus, returnOnlyEntry, oldContents⟩ := spec.physical r returned d owner
      have image : levelPartialGraftEncode partition r = levelGraftConeVertex d a :=
        level_partial_graft_encode_cone partition d a
      have nonroot : a ≠ data.root d := by
        intro same
        apply (oldContents d).1
        rw [image, same]
      have oldGraph := level_graft_old_strong cones frees data spec.contents (levelPartialGraftEncode partition r)
        oldContents (by rw [image]; intro same; cases same)
        (fun _ => by rw [image]; intro same; cases same) allowed
        (levelPartialAssemblyReturn partition ret) spec.assembly spec.freeEscape
      refine ⟨graph_iso_surviving_strong_pullback (levelPartialGraftIso partition data) r oldGraph, ?_⟩
      intro v
      change levelGraftRelation data (levelPartialGraftEncode partition r) (levelPartialGraftEncode partition v) ↔ _
      rw [image, level_graft_absorbed_return_only_entry data d a nonroot focus returnOnlyEntry]
      exact level_partial_encode_none_iff partition v

theorem level_marked_decoration_graft_spec (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    LevelMarkedFlatSpec (levelPartialGraftRelation partition data) h seeds ret where
  seedNonroot := spec.seedNonroot
  properReturn := spec.properReturn
  strong := level_partial_graft_strong listing partition data spec.contents seeds
    (levelPartialAssemblyReturn partition ret) spec.assembly spec.freeEscape
  flat := level_partial_graft_flat partition data spec.contents seeds
    (levelPartialAssemblyReturn partition ret) spec.assembly
  loopless := level_partial_graft_loopless partition data spec.contents seeds
    (levelPartialAssemblyReturn partition ret) spec.assembly
  marked := level_partial_graft_seed_valid listing partition data spec.contents seeds
    (levelPartialAssemblyReturn partition ret) spec.assembly spec.freeEscape spec.seedNonroot spec.covered spec.marked
  physical := level_marked_decoration_physical listing partition data seeds ret spec

noncomputable def levelMarkedDecorationGraph (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
    (decoration : LevelMarkedDecoration listing h seeds ret) : LevelMarkedFlatGraph V h seeds ret :=
  ⟨levelPartialGraftRelation decoration.fst decoration.snd.val,
    level_marked_decoration_graft_spec listing decoration.fst decoration.snd.val seeds ret decoration.snd.property⟩

end ReducibleFlow.Formal

