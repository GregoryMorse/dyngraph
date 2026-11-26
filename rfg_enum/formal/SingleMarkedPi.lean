module
public import PiCounting
public import LabelIso

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {B : A → Type w} {X : Type z}

abbrev SingleMarkedPi (B : A → Type w) (atSlot : A) (allowed : B atSlot → X → Prop) :=
  {pair : (∀ a, B a) × X // allowed (pair.fst atSlot) pair.snd}

noncomputable def joinPiSlot (atSlot : A) (value : B atSlot)
    (rest : ∀ a : {a // a ≠ atSlot}, B a.val) : ∀ a, B a := by
  classical
  exact fun a => if same : a = atSlot then same.symm ▸ value else rest ⟨a, same⟩

theorem join_pi_slot_at (atSlot : A) (value : B atSlot)
    (rest : ∀ a : {a // a ≠ atSlot}, B a.val) : joinPiSlot atSlot value rest atSlot = value := by
  simp [joinPiSlot]

theorem join_pi_slot_other (atSlot : A) (value : B atSlot)
    (rest : ∀ a : {a // a ≠ atSlot}, B a.val) (a : {a // a ≠ atSlot}) :
    joinPiSlot atSlot value rest a.val = rest a := by
  simp [joinPiSlot, a.property]

def splitSingleMarkedPi (atSlot : A) (allowed : B atSlot → X → Prop)
    (data : SingleMarkedPi B atSlot allowed) :
    {pair : B atSlot × X // allowed pair.fst pair.snd} ×
      (∀ a : {a // a ≠ atSlot}, B a.val) :=
  (⟨(data.val.fst atSlot, data.val.snd), data.property⟩, fun a => data.val.fst a.val)

noncomputable def joinSingleMarkedPi (atSlot : A) (allowed : B atSlot → X → Prop)
    (data : {pair : B atSlot × X // allowed pair.fst pair.snd} ×
      (∀ a : {a // a ≠ atSlot}, B a.val)) : SingleMarkedPi B atSlot allowed :=
  ⟨(joinPiSlot atSlot data.fst.val.fst data.snd, data.fst.val.snd), by
    change allowed (joinPiSlot atSlot data.fst.val.fst data.snd atSlot) data.fst.val.snd
    rw [join_pi_slot_at]
    exact data.fst.property⟩

theorem single_marked_pi_join_split (atSlot : A) (allowed : B atSlot → X → Prop)
    (data : SingleMarkedPi B atSlot allowed) :
    joinSingleMarkedPi atSlot allowed (splitSingleMarkedPi atSlot allowed data) = data := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · funext a
    by_cases same : a = atSlot
    · subst a
      exact join_pi_slot_at _ _ _
    · exact join_pi_slot_other _ _ _ ⟨a, same⟩
  · rfl

theorem single_marked_pi_split_join (atSlot : A) (allowed : B atSlot → X → Prop)
    (data : {pair : B atSlot × X // allowed pair.fst pair.snd} ×
      (∀ a : {a // a ≠ atSlot}, B a.val)) :
    splitSingleMarkedPi atSlot allowed (joinSingleMarkedPi atSlot allowed data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (join_pi_slot_at _ _ _) rfl
  · funext a
    exact join_pi_slot_other _ _ _ a

noncomputable def singleMarkedPiLabels (atSlot : A) (allowed : B atSlot → X → Prop) :
    LabelIso (SingleMarkedPi B atSlot allowed)
      ({pair : B atSlot × X // allowed pair.fst pair.snd} ×
        (∀ a : {a // a ≠ atSlot}, B a.val)) :=
  ⟨splitSingleMarkedPi atSlot allowed, joinSingleMarkedPi atSlot allowed,
    single_marked_pi_join_split atSlot allowed, single_marked_pi_split_join atSlot allowed⟩

theorem single_marked_pi_count (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (defaultValue : ∀ a, B a)
    (atSlot : A) (allowed : B atSlot → X → Prop)
    (marked : FiniteListing {pair : B atSlot × X // allowed pair.fst pair.snd})
    (finite : Nonempty (FiniteListing (SingleMarkedPi B atSlot allowed))) :
    finiteCardinality finite = finiteCardinality ⟨marked⟩ *
      ((subtypeListing domain (fun a => a ≠ atSlot)).elements.map
        (fun a => finiteCardinality ⟨fibers a.val⟩)).prod := by
  let others := subtypeListing domain (fun a => a ≠ atSlot)
  let rest := piListing others (fun a => fibers a.val) (fun a => defaultValue a.val)
  have split := cardinality_bijection finite ⟨productListing marked rest⟩
    (splitSingleMarkedPi atSlot allowed) (joinSingleMarkedPi atSlot allowed)
    (single_marked_pi_join_split atSlot allowed) (single_marked_pi_split_join atSlot allowed)
  have product := cardinality_product ⟨marked⟩ ⟨rest⟩ ⟨productListing marked rest⟩
  have independent := cardinality_pi others (fun a => ⟨fibers a.val⟩)
    (fun a => defaultValue a.val) ⟨rest⟩
  exact split.trans (product.trans (congrArg (fun count => finiteCardinality ⟨marked⟩ * count) independent))

end ReducibleFlow.Formal

