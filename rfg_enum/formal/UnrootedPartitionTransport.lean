module
public import ExecutableBlockSupport

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def relabelSetoid (iso : LabelIso V W) (partition : Setoid V) : Setoid W where
  r := fun a b => partition.r (iso.backward a) (iso.backward b)
  iseqv := ⟨fun a => partition.refl _, fun same => partition.symm same,
    fun first second => partition.trans first second⟩

theorem relabel_setoid_roundtrip (iso : LabelIso V W) (partition : Setoid V) :
    relabelSetoid iso.symm (relabelSetoid iso partition) = partition := by
  apply partition_ext
  intro a b
  change partition.r (iso.backward (iso.forward a)) (iso.backward (iso.forward b)) ↔ partition.r a b
  rw [iso.left_inverse, iso.left_inverse]

def unrootedSetoidLabels (iso : LabelIso V W) : LabelIso (Setoid V) (Setoid W) where
  forward := relabelSetoid iso
  backward := relabelSetoid iso.symm
  left_inverse := relabel_setoid_roundtrip iso
  right_inverse := relabel_setoid_roundtrip iso.symm

def relabelQuotientForward (iso : LabelIso V W) (partition : Setoid V) :
    Quotient partition → Quotient (relabelSetoid iso partition) :=
  Quotient.lift (fun v => Quotient.mk _ (iso.forward v)) (fun a b same => by
    apply Quotient.sound
    change partition.r (iso.backward (iso.forward a)) (iso.backward (iso.forward b))
    rw [iso.left_inverse, iso.left_inverse]
    exact same)

def relabelQuotientBackward (iso : LabelIso V W) (partition : Setoid V) :
    Quotient (relabelSetoid iso partition) → Quotient partition :=
  Quotient.lift (fun v => Quotient.mk _ (iso.backward v)) (fun _ _ same => Quotient.sound same)

def unrootedQuotientLabels (iso : LabelIso V W) (partition : Setoid V) :
    LabelIso (Quotient partition) (Quotient (relabelSetoid iso partition)) where
  forward := relabelQuotientForward iso partition
  backward := relabelQuotientBackward iso partition
  left_inverse block := by
    induction block using Quotient.inductionOn with
    | h v => change Quotient.mk partition (iso.backward (iso.forward v)) = Quotient.mk partition v
             rw [iso.left_inverse]
  right_inverse block := by
    induction block using Quotient.inductionOn with
    | h v => change Quotient.mk _ (iso.forward (iso.backward v)) = Quotient.mk _ v
             rw [iso.right_inverse]

def unrootedBlockLabels (iso : LabelIso V W) (partition : Setoid V) (block : Quotient partition) :
    LabelIso {v : V // Quotient.mk partition v = block}
      {v : W // Quotient.mk (relabelSetoid iso partition) v =
        (unrootedQuotientLabels iso partition).forward block} where
  forward v := ⟨iso.forward v.val, congrArg (relabelQuotientForward iso partition) v.property⟩
  backward v := ⟨iso.backward v.val, by
    have same := congrArg (relabelQuotientBackward iso partition) v.property
    exact same.trans ((unrootedQuotientLabels iso partition).left_inverse block)⟩
  left_inverse v := Subtype.ext (iso.left_inverse v.val)
  right_inverse v := Subtype.ext (iso.right_inverse v.val)

theorem unrooted_block_total_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (block : Quotient partition) :
    ((partitionBlockListing source partition block).elements.map (fun v => first v.val)).sum =
      ((partitionBlockListing target (relabelSetoid iso partition)
        ((unrootedQuotientLabels iso partition).forward block)).elements.map (fun v => second v.val)).sum :=
  weighted_sum_relabel _ _ (unrootedBlockLabels iso partition block) _ _ (fun v => weights v.val)

theorem unrooted_block_kernel_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (block : Quotient partition) (t : Nat) :
    blockMassKernel (partitionBlockListing source partition block) (fun v => first v.val) t =
      blockMassKernel (partitionBlockListing target (relabelSetoid iso partition)
        ((unrootedQuotientLabels iso partition).forward block)) (fun v => second v.val) t :=
  block_mass_kernel_relabel _ _ (unrootedBlockLabels iso partition block) _ _ (fun v => weights v.val) t

end ReducibleFlow.Formal

