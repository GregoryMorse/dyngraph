module
public import RootRegionBijection

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

noncomputable def nonemptyPredicateListing (listing : FiniteListing A) :
    FiniteListing {bits : A → Prop // ∃ a, bits a} :=
  subtypeListing (predicateListing listing.elements listing.complete) _

theorem nonempty_predicate_count (listing : FiniteListing A) :
    finiteCardinality ⟨nonemptyPredicateListing listing⟩ = 2 ^ listing.elements.length - 1 := by
  classical
  let predicates := predicateListing listing.elements listing.complete
  let emptyListing := subtypeListing predicates (fun bits => ¬ ∃ a, bits a)
  let emptyBit : {bits : A → Prop // ¬ ∃ a, bits a} := ⟨fun _ => False, by simp⟩
  have unique : ∀ bits : {bits : A → Prop // ¬ ∃ a, bits a}, bits = emptyBit := by
    intro bits
    apply Subtype.ext
    funext a
    apply propext
    exact ⟨fun selected => bits.property ⟨a, selected⟩, False.elim⟩
  have emptyCount : finiteCardinality ⟨emptyListing⟩ = 1 := by
    rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => emptyBit)
      (fun bits => (unique bits).symm) (fun v => by cases v; rfl)]
    exact cardinality_from_listing ⟨unitListing⟩ unitListing
  have split := cardinality_predicate_split ⟨predicates⟩ (fun bits => ∃ a, bits a)
    ⟨nonemptyPredicateListing listing⟩ ⟨emptyListing⟩
  rw [cardinality_predicates listing, emptyCount] at split
  omega

def TagFiber (tag : A → C) (c : C) := {a // tag a = c}

def TagBits (tag : A → C) (required : C → Prop) (c : C) :=
  {bits : TagFiber tag c → Prop // required c → ∃ a, bits a}

def CoverTagBits (tag : A → C) (required : C → Prop) :=
  {bits : A → Prop // ∀ c, required c → ∃ a, tag a = c ∧ bits a}

noncomputable def tagFiberListing (listing : FiniteListing A) (tag : A → C) (c : C) :
    FiniteListing (TagFiber tag c) := subtypeListing listing _

noncomputable def tagBitsListing (listing : FiniteListing A) (tag : A → C)
    (required : C → Prop) (c : C) : FiniteListing (TagBits tag required c) :=
  subtypeListing (predicateListing (tagFiberListing listing tag c).elements
    (tagFiberListing listing tag c).complete) _

noncomputable def coverTagBitsListing (listing : FiniteListing A) (tag : A → C)
    (required : C → Prop) : FiniteListing (CoverTagBits tag required) :=
  subtypeListing (predicateListing listing.elements listing.complete) _

def splitTagBits {tag : A → C} {required : C → Prop}
    (bits : CoverTagBits tag required) (c : C) : TagBits tag required c :=
  ⟨fun a => bits.val a.val, fun needed => by
    obtain ⟨a, label, selected⟩ := bits.property c needed
    exact ⟨⟨a, label⟩, selected⟩⟩

def joinTagBits {tag : A → C} {required : C → Prop}
    (bits : ∀ c, TagBits tag required c) : CoverTagBits tag required :=
  ⟨fun a => (bits (tag a)).val ⟨a, rfl⟩, fun c needed => by
    obtain ⟨a, selected⟩ := (bits c).property needed
    rcases a with ⟨a, label⟩
    subst c
    exact ⟨a, rfl, selected⟩⟩

theorem join_split_tag_bits {tag : A → C} {required : C → Prop}
    (bits : CoverTagBits tag required) : joinTagBits (splitTagBits bits) = bits := by
  apply Subtype.ext
  rfl

theorem split_join_tag_bits {tag : A → C} {required : C → Prop}
    (bits : ∀ c, TagBits tag required c) : splitTagBits (joinTagBits bits) = bits := by
  funext c
  apply Subtype.ext
  funext a
  change (bits (tag a.val)).val ⟨a.val, rfl⟩ = (bits c).val a
  cases a with
  | mk a same => cases same; rfl

noncomputable def defaultTagBits (tag : A → C) (required : C → Prop)
    (witness : ∀ c, required c → ∃ a, tag a = c) (c : C) : TagBits tag required c := by
  classical
  by_cases needed : required c
  · let a := Classical.choose (witness c needed)
    have label := Classical.choose_spec (witness c needed)
    exact ⟨fun x => x.val = a, fun _ => ⟨⟨a, label⟩, rfl⟩⟩
  · exact ⟨fun _ => False, fun h => False.elim (needed h)⟩

theorem tag_bits_count (listing : FiniteListing A) (tag : A → C)
    (required : C → Prop) [DecidablePred required] (c : C) :
    finiteCardinality ⟨tagBitsListing listing tag required c⟩ =
      if required c then 2 ^ (tagFiberListing listing tag c).elements.length - 1
      else 2 ^ (tagFiberListing listing tag c).elements.length := by
  classical
  by_cases needed : required c
  · rw [if_pos needed]
    rw [cardinality_bijection _ ⟨nonemptyPredicateListing (tagFiberListing listing tag c)⟩
      (fun bits => ⟨bits.val, bits.property needed⟩)
      (fun bits => ⟨bits.val, fun _ => bits.property⟩)
      (fun _ => rfl) (fun _ => rfl)]
    exact nonempty_predicate_count _
  · rw [if_neg needed]
    let fiber := tagFiberListing listing tag c
    rw [cardinality_bijection _ ⟨predicateListing fiber.elements fiber.complete⟩
      (fun bits => bits.val) (fun bits => ⟨bits, fun h => False.elim (needed h)⟩)
      (fun _ => rfl) (fun _ => rfl)]
    exact cardinality_predicates fiber _

/-- Bits on disjoint fibers are independent, including the requirement
that each selected fiber have a nonempty set of true bits. -/
theorem cover_tag_bits_count (listing : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (required : C → Prop) [DecidablePred required]
    (witness : ∀ c, required c → ∃ a, tag a = c) :
    finiteCardinality ⟨coverTagBitsListing listing tag required⟩ =
      (classes.elements.map (fun c =>
        if required c then 2 ^ (tagFiberListing listing tag c).elements.length - 1
        else 2 ^ (tagFiberListing listing tag c).elements.length)).prod := by
  let fibers := tagBitsListing listing tag required
  let defaults := defaultTagBits tag required witness
  let choices := piListing classes fibers defaults
  rw [cardinality_bijection _ ⟨choices⟩ splitTagBits joinTagBits
    join_split_tag_bits split_join_tag_bits,
    cardinality_pi classes (fun c => ⟨fibers c⟩) defaults ⟨choices⟩]
  exact congrArg List.prod (List.map_congr_left (fun c _ => tag_bits_count listing tag required c))

theorem tag_fiber_size_sum (listing : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) :
    (classes.elements.map (fun c => (tagFiberListing listing tag c).elements.length)).sum =
      listing.elements.length := by
  let fibers := tagFiberListing listing tag
  let allFibers := sigmaListing classes fibers
  let split : A → Sigma (TagFiber tag) := fun a => ⟨tag a, ⟨a, rfl⟩⟩
  let join : Sigma (TagFiber tag) → A := fun value => value.snd.val
  have left : ∀ a, join (split a) = a := fun _ => rfl
  have right : ∀ value, split (join value) = value := by
    intro ⟨c, a, same⟩
    cases same
    rfl
  have count := cardinality_bijection ⟨listing⟩ ⟨allFibers⟩ split join left right
  rw [cardinality_sigma classes (fun c => ⟨fibers c⟩) ⟨allFibers⟩,
    cardinality_from_listing _ listing] at count
  have sizes : (classes.elements.map (fun c => finiteCardinality ⟨fibers c⟩)).sum =
      (classes.elements.map (fun c => (fibers c).elements.length)).sum :=
    congrArg List.sum (List.map_congr_left (fun c _ => cardinality_from_listing _ (fibers c)))
  exact sizes.symm.trans count.symm

theorem sum_weight_filter_split (labels : List C) (required : C → Prop)
    [DecidablePred required] (size : C → Nat) :
    ((labels.filter (fun c => decide (required c))).map size).sum +
      ((labels.filter (fun c => decide (¬ required c))).map size).sum =
      (labels.map size).sum := by
  induction labels with
  | nil => rfl
  | cons c labels ih =>
    simp only [decide_not] at ih
    by_cases needed : required c <;> simp [needed, ih, Nat.add_assoc, Nat.add_left_comm]

theorem mixed_power_product (labels : List C) (required : C → Prop)
    [DecidablePred required] (size : C → Nat) :
    (labels.map (fun c => if required c then 2 ^ size c - 1 else 2 ^ size c)).prod =
      ((labels.filter (fun c => decide (required c))).map (fun c => 2 ^ size c - 1)).prod *
        2 ^ ((labels.filter (fun c => decide (¬ required c))).map size).sum := by
  induction labels with
  | nil => rfl
  | cons c labels ih =>
    by_cases needed : required c <;>
      simp [needed, ih, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

end ReducibleFlow.Formal

