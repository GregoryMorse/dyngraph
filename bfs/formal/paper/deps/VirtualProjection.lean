module
public import VirtualNodeRemoval

@[expose] public section

/-! Logical parent and level fields determine the corresponding raw
parent and presence fields under the concrete tree invariant. This also
distinguishes an absent node from a present dummy root child. -/
namespace DynamicLexBFS.VirtualProjection
open VirtualTree VirtualTreeFacts
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem present_at (r : α) (old new : State α) (v : α)
    (ho : Model r old) (hn : Model r new) (hl : old.level v = new.level v) :
    old.present v = new.present v := by
  have hi : old.present v = true ↔ new.present v = true := by
    constructor
    · intro hp
      obtain ⟨n,hlevel⟩ := (ho.level_present v).mpr hp
      exact (hn.level_present v).mp ⟨n,hl.symm.trans hlevel⟩
    · intro hp
      obtain ⟨n,hlevel⟩ := (hn.level_present v).mpr hp
      exact (ho.level_present v).mp ⟨n,hl.trans hlevel⟩
  cases hp : old.present v <;> cases hq : new.present v <;> simp_all

theorem parent_at (r : α) (old new : State α) (v : α)
    (ho : Model r old) (hn : Model r new)
    (hp : parent r old v = parent r new v) (hl : old.level v = new.level v) :
    old.parent v = new.parent v := by
  by_cases hv : v = r
  · subst v
    exact ho.root_parent.trans hn.root_parent.symm
  · cases hpar : parent r old v with
    | some p =>
      exact (parent_some_raw r old v p hpar).1.trans
        (parent_some_raw r new v p (hp.symm.trans hpar)).1.symm
    | none =>
      have hpresence := present_at r old new v ho hn hl
      cases hb : old.present v with
      | false =>
        exact (absent_parent r old ho v hb).trans
          (absent_parent r new hn v (hpresence.symm.trans hb)).symm
      | true =>
        exact (none_dummy r old ho v hv hb hpar).1.trans
          (none_dummy r new hn v hv (hpresence.symm.trans hb) (hp.symm.trans hpar)).1.symm

end DynamicLexBFS.VirtualProjection
