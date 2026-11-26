module
public import TaggedPredicateCounting
public import SelectedEventAvoidance

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {C : Type w} {H : Type z}

abbrev TagReturnPopulation (H : Type z) (A : Type u) := H × (A → Prop)

noncomputable def tagReturnPopulationListing (vertices : FiniteListing A) (headers : FiniteListing H) :
    FiniteListing (TagReturnPopulation H A) :=
  productListing headers (predicateListing vertices.elements vertices.complete)

def TagReturnMiss (tag : A → C) (needed : H → C → Prop) (data : TagReturnPopulation H A) (head : C) : Prop :=
  needed data.fst head ∧ ∀ vertex, tag vertex = head → ¬ data.snd vertex

theorem tag_return_no_miss_iff (classes : FiniteListing C) (tag : A → C) (needed : H → C → Prop)
    (data : TagReturnPopulation H A) :
    ¬ SomeHit classes.elements (TagReturnMiss tag needed data) ↔
      ∀ head, needed data.fst head → ∃ vertex, tag vertex = head ∧ data.snd vertex := by
  classical
  constructor
  · intro noMiss head required
    by_cases covered : ∃ vertex, tag vertex = head ∧ data.snd vertex
    · exact covered
    · exact False.elim (noMiss ⟨head, classes.complete head, required,
        fun vertex owned selected => covered ⟨vertex, owned, selected⟩⟩)
  · intro covered ⟨head, _, required, missed⟩
    obtain ⟨vertex, owned, selected⟩ := covered head required
    exact missed vertex owned selected

abbrev TaggedReturnAssembly (tag : A → C) (needed : H → C → Prop) :=
  Sigma (fun header : H => CoverTagBits tag (needed header))

noncomputable def taggedReturnAssemblyListing (vertices : FiniteListing A) (headers : FiniteListing H)
    (tag : A → C) (needed : H → C → Prop) : FiniteListing (TaggedReturnAssembly tag needed) :=
  sigmaListing headers (fun header => coverTagBitsListing vertices tag (needed header))

theorem tagged_return_assembly_avoidance_count (vertices : FiniteListing A) (headers : FiniteListing H)
    (classes : FiniteListing C) (tag : A → C) (needed : H → C → Prop) :
    finiteCardinality ⟨taggedReturnAssemblyListing vertices headers tag needed⟩ =
      finiteCardinality ⟨subtypeListing (tagReturnPopulationListing vertices headers)
        (fun data => ¬ SomeHit classes.elements (TagReturnMiss tag needed data))⟩ :=
  cardinality_bijection _ _
    (fun data => ⟨(data.fst, data.snd.val), (tag_return_no_miss_iff classes tag needed _).mpr data.snd.property⟩)
    (fun data => ⟨data.val.fst, ⟨data.val.snd, (tag_return_no_miss_iff classes tag needed _).mp data.property⟩⟩)
    (fun _ => rfl) (fun _ => Subtype.ext rfl)

def taggedReturnMissLabels (classes : FiniteListing C) (tag : A → C)
    (needed : H → C → Prop) (selected : C → Prop) :
    LabelIso {data : TagReturnPopulation H A // SelectionHit classes.elements (TagReturnMiss tag needed data) selected}
      ({header : H // ∀ head, selected head → needed header head} ×
        {bits : A → Prop // ∀ vertex, selected (tag vertex) → ¬ bits vertex}) where
  forward data :=
    (⟨data.val.fst, fun head chosen => (data.property head (classes.complete head) chosen).1⟩,
      ⟨data.val.snd, fun vertex chosen => (data.property (tag vertex) (classes.complete _) chosen).2 vertex rfl⟩)
  backward data := ⟨(data.fst.val, data.snd.val), fun head _ chosen =>
    ⟨data.fst.property head chosen, fun vertex owned => data.snd.property vertex (owned.symm ▸ chosen)⟩⟩
  left_inverse _data := Subtype.ext rfl
  right_inverse _data := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem tagged_return_miss_intersection_count (vertices : FiniteListing A) (headers : FiniteListing H)
    (classes : FiniteListing C) (tag : A → C) (needed : H → C → Prop) (selected : C → Prop) :
    finiteCardinality ⟨selectedEventListing (tagReturnPopulationListing vertices headers) classes
      (TagReturnMiss tag needed) selected⟩ =
      finiteCardinality ⟨subtypeListing headers (fun header => ∀ head, selected head → needed header head)⟩ *
        2 ^ (vertices.elements.length - selectionSize vertices.elements (fun vertex => selected (tag vertex))) := by
  let labels := taggedReturnMissLabels classes tag needed selected
  let marked := subtypeListing headers (fun header => ∀ head, selected head → needed header head)
  let avoiding := avoidingPredicateListing vertices (fun vertex => selected (tag vertex))
  rw [cardinality_bijection _ ⟨productListing marked avoiding⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_product ⟨marked⟩ ⟨avoiding⟩, avoiding_predicate_count]

/-- Exact signed return-set count over arbitrary tag fibers and a literal
header population. Events are the missed required fibers. Empty domains,
empty event sets and fibers without representatives are retained. -/
theorem tagged_return_assembly_signed_sieve (vertices : FiniteListing A) (headers : FiniteListing H)
    (classes : FiniteListing C) (tag : A → C) (needed : H → C → Prop) :
    (finiteCardinality ⟨taggedReturnAssemblyListing vertices headers tag needed⟩ : Int) =
      ((predicateCandidates classes.elements).map (fun selected =>
        AlternatingSign (selectionSize classes.elements selected) *
          (finiteCardinality ⟨subtypeListing headers (fun header => ∀ head, selected head → needed header head)⟩ : Int) *
            (2 ^ (vertices.elements.length - selectionSize vertices.elements (fun vertex => selected (tag vertex))) : Nat))).sum := by
  classical
  rw [tagged_return_assembly_avoidance_count vertices headers classes tag needed,
    selected_event_avoidance_count (tagReturnPopulationListing vertices headers) classes (TagReturnMiss tag needed)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [tagged_return_miss_intersection_count vertices headers classes tag needed selected, Int.natCast_mul, Int.mul_assoc]

end ReducibleFlow.Formal

