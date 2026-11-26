module
public import LevelMarkedReturnRepresentation

@[expose] public section

/-! Exactly which cone-root escape bits may vary in a complete independent
decoration. The criterion uses actual non-return content edges. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelGraftWithOwnEscapes {C F : Type u} {B : C → Type u}
    (data : LevelConeGraftData C F B) (escape : C → Bool) : LevelConeGraftData C F B :=
  {data with ownEscape := escape}

def LevelConeNonReturnOut (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) : Prop :=
  ∃ b : LevelPartialFiber partition c,
    (∀ r, ret = some r → b.val ≠ r) ∧ data.content c (data.root c) b

theorem level_marked_cone_escape_rule (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    ∀ c, ¬ LevelConeNonReturnOut partition data ret c → data.ownEscape c = true := by
  intro c zero
  cases ret with
  | none =>
      apply (spec.contents c).2.2.2
      intro b edge
      exact zero ⟨b, (by intro r returned; cases returned), edge⟩
  | some r =>
      cases owner : partition.owner r with
      | none =>
          apply (spec.contents c).2.2.2
          intro b edge
          apply zero
          refine ⟨b, ?_, edge⟩
          intro s returned same
          have rs : r = s := Option.some.inj returned
          have br : b.val = r := same.trans rs.symm
          have impossible := b.property
          rw [br, owner] at impossible
          cases impossible
      | some d =>
          let root : LevelPartialRoot partition := ⟨d, (partition.assigned r d owner).2⟩
          have old := (spec.physical r rfl root owner).2.2
          apply (old c).2.2
          intro b edge
          apply zero
          refine ⟨b.val, ?_, edge⟩
          intro s returned same
          have rs : r = s := Option.some.inj returned
          have br : b.val.val = r := same.trans rs.symm
          apply b.property
          exact (level_partial_graft_encode_cone partition c b.val).symm.trans
            (congrArg (levelPartialGraftEncode partition) br)

theorem level_partial_cone_vertex_survives (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) (b : LevelPartialFiber partition c) (r : V) (different : b.val ≠ r) :
    levelGraftConeVertex (F := LevelPartialFree partition) c b ≠ levelPartialGraftEncode partition r := by
  intro same
  have images := (level_partial_graft_encode_cone partition c b).trans same
  exact different (label_iso_injective (levelPartialGraftLabels partition) images)

theorem level_marked_decoration_own_escape_iff (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
    (escape : LevelPartialRoot partition → Bool) :
    LevelMarkedDecorationSpec listing partition (levelGraftWithOwnEscapes data escape) seeds ret ↔
      (∀ c, ¬ LevelConeNonReturnOut partition data ret c → escape c = true) := by
  constructor
  · intro varied
    exact level_marked_cone_escape_rule listing partition (levelGraftWithOwnEscapes data escape) seeds ret varied
  · intro forced
    refine ⟨spec.seedNonroot, spec.properReturn, spec.roots, spec.covered, ?_, spec.assembly,
      spec.freeEscape, spec.marked, ?_⟩
    · intro c
      refine ⟨(spec.contents c).1, (spec.contents c).2.1, (spec.contents c).2.2.1, ?_⟩
      intro zero
      exact forced c (fun outgoing => zero outgoing.choose outgoing.choose_spec.2)
    · intro r returned c member
      obtain ⟨focus, returnOnlyEntry, old⟩ := spec.physical r returned c member
      refine ⟨focus, returnOnlyEntry, ?_⟩
      intro d
      refine ⟨(old d).1, (old d).2.1, ?_⟩
      intro zero
      apply forced d
      rintro ⟨b, nonreturn, edge⟩
      exact zero ⟨b, level_partial_cone_vertex_survives partition d b r (nonreturn r returned)⟩ edge

end ReducibleFlow.Formal

