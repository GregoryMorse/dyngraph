module
public import LevelConeGraft
public import LabelIso

@[expose] public section

/-! Independent partial pointed partitions on the original labels.
Assigned singleton fibers are cones; unassigned non-entry labels are frees. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure LevelPartialPartition (V : Type u) (h : V) where
  owner : V → Option V
  entry : owner h = none
  assigned : ∀ v c, owner v = some c → c ≠ h ∧ owner c = some c

theorem level_partial_partition_ext {h : V} {first second : LevelPartialPartition V h}
    (owners : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases owners
  rfl

abbrev LevelPartialRoot {h : V} (partition : LevelPartialPartition V h) :=
  {c // partition.owner c = some c}

abbrev LevelPartialFiber {h : V} (partition : LevelPartialPartition V h) (c : LevelPartialRoot partition) :=
  {v // partition.owner v = some c.val}

abbrev LevelPartialFree {h : V} (partition : LevelPartialPartition V h) :=
  {v // v ≠ h ∧ partition.owner v = none}

def levelPartialFiberRoot {h : V} (partition : LevelPartialPartition V h) (c : LevelPartialRoot partition) :
    LevelPartialFiber partition c := ⟨c.val, c.property⟩

theorem level_partial_root_nonentry {h : V} (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) : c.val ≠ h :=
  (partition.assigned c.val c.val c.property).1

theorem level_partial_fiber_nonentry {h : V} (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) (v : LevelPartialFiber partition c) : v.val ≠ h := by
  intro same
  have image := v.property
  rw [same, partition.entry] at image
  cases image

theorem level_partial_fiber_root_unique {h : V} (partition : LevelPartialPartition V h)
    (c d : LevelPartialRoot partition) (v : V)
    (first : partition.owner v = some c.val) (second : partition.owner v = some d.val) : c = d :=
  Subtype.ext (Option.some.inj (first.symm.trans second))

abbrev LevelPartialGraftVertex {h : V} (partition : LevelPartialPartition V h) :=
  LevelConeGraftVertex (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition)

def levelPartialGraftDecode {h : V} (partition : LevelPartialPartition V h) :
    LevelPartialGraftVertex partition → V
  | none => h
  | some (.inl pair) => pair.snd.val
  | some (.inr f) => f.val

noncomputable def levelPartialGraftEncode {h : V} (partition : LevelPartialPartition V h) (v : V) :
    LevelPartialGraftVertex partition := by
  classical
  exact if root : v = h then none else
    match image : partition.owner v with
    | none => some (.inr ⟨v, root, image⟩)
    | some c => some (.inl ⟨⟨c, (partition.assigned v c image).2⟩, ⟨v, image⟩⟩)

theorem level_partial_graft_decode_encode {h : V} (partition : LevelPartialPartition V h) (v : V) :
    levelPartialGraftDecode partition (levelPartialGraftEncode partition v) = v := by
  classical
  unfold levelPartialGraftEncode
  split
  · rename_i root
    exact root.symm
  · split <;> rfl

theorem level_partial_graft_encode_root {h : V} (partition : LevelPartialPartition V h) :
    levelPartialGraftEncode partition h = none := by
  classical
  rw [levelPartialGraftEncode, dite_eq_left (rfl : h = h)]

theorem level_partial_graft_encode_free {h : V} (partition : LevelPartialPartition V h)
    (f : LevelPartialFree partition) : levelPartialGraftEncode partition f.val = levelGraftFreeVertex f := by
  classical
  rw [levelPartialGraftEncode, dite_eq_right f.property.1]
  split
  · rfl
  · rename_i c image
    have impossible := image.symm.trans f.property.2
    cases impossible

theorem level_partial_graft_encode_cone {h : V} (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) (v : LevelPartialFiber partition c) :
    levelPartialGraftEncode partition v.val = levelGraftConeVertex c v := by
  classical
  rw [levelPartialGraftEncode, dite_eq_right (level_partial_fiber_nonentry partition c v)]
  split
  · rename_i image
    have impossible := image.symm.trans v.property
    cases impossible
  · rename_i d image
    have same : d = c.val := Option.some.inj (image.symm.trans v.property)
    subst d
    rfl

theorem level_partial_graft_encode_decode {h : V} (partition : LevelPartialPartition V h)
    (v : LevelPartialGraftVertex partition) :
    levelPartialGraftEncode partition (levelPartialGraftDecode partition v) = v := by
  cases v with
  | none => exact level_partial_graft_encode_root partition
  | some v =>
      cases v with
      | inr f => exact level_partial_graft_encode_free partition f
      | inl pair => exact level_partial_graft_encode_cone partition pair.fst pair.snd

noncomputable def levelPartialGraftLabels {h : V} (partition : LevelPartialPartition V h) :
    LabelIso V (LevelPartialGraftVertex partition) where
  forward := levelPartialGraftEncode partition
  backward := levelPartialGraftDecode partition
  left_inverse := level_partial_graft_decode_encode partition
  right_inverse := level_partial_graft_encode_decode partition

end ReducibleFlow.Formal

