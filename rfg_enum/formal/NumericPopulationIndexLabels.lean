module
public import ColorPopulationRealizer
public import Init.Data.List.Find

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {V : Type w}

def numericPopulationTotal (classes : FiniteListing I) (counts : I → Nat) : Nat :=
  (classes.elements.map counts).sum

def numericPopulationIndexListing (classes : FiniteListing I) (counts : I → Nat) :
    FiniteListing (Fin (numericPopulationTotal classes counts)) :=
  finListing (numericPopulationTotal classes counts)

/-- Explicit canonical finite labels read the repeated class word.
This is an executable construction from population counts alone. -/
def numericPopulationIndexTag (classes : FiniteListing I) (counts : I → Nat) :
    Fin (numericPopulationTotal classes counts) → I :=
  colorPopulationOrderedAssignment (numericPopulationIndexListing classes counts) classes counts (by
    simp [numericPopulationIndexListing, finListing, numericPopulationTotal])

theorem numeric_population_index_fiber [DecidableEq I] (classes : FiniteListing I)
    (counts : I → Nat) (i : I) :
    (tagFiberListing (numericPopulationIndexListing classes counts)
      (numericPopulationIndexTag classes counts) i).elements.length = counts i :=
  color_population_ordered_assignment_fiber _ _ _ _ i

def numericPopulationMarkedCount (classes : FiniteListing I) (counts : I → Nat)
    (marked : I → Bool) : Nat :=
  (classes.elements.map (fun i => if marked i then counts i else 0)).sum

theorem boolean_marked_filter_length (labels : List V) (marked : V → Bool) :
    (labels.filter marked).length =
      (labels.map (fun v => if marked v then 1 else 0)).sum := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    cases hit : marked v <;> simp [hit, ih, Nat.add_comm]

theorem numeric_population_index_marked_count [DecidableEq I]
    (classes : FiniteListing I) (counts : I → Nat) (marked : I → Bool) :
    ((numericPopulationIndexListing classes counts).elements.filter
      (fun v => marked (numericPopulationIndexTag classes counts v))).length =
      numericPopulationMarkedCount classes counts marked := by
  rw [boolean_marked_filter_length]
  have grouped := color_population_weighted_sum (numericPopulationIndexListing classes counts)
    classes (numericPopulationIndexTag classes counts) (fun i => if marked i then 1 else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (tagFiberListing (numericPopulationIndexListing classes counts)
    (numericPopulationIndexTag classes counts) i).elements.length *
      (if marked i then 1 else 0) = if marked i then counts i else 0
  rw [numeric_population_index_fiber]
  cases marked i <;> simp

theorem list_small_members_equal (labels : List V) (small : labels.length ≤ 1)
    {first second : V} (firstMem : first ∈ labels) (secondMem : second ∈ labels) : first = second := by
  cases labels with
  | nil => cases firstMem
  | cons head tail =>
    have empty : tail = [] := by
      have zero : tail.length = 0 := by simp only [List.length_cons] at small; omega
      cases tail with
      | nil => rfl
      | cons next rest => simp only [List.length_cons] at zero; omega
    subst tail
    exact (List.mem_singleton.mp firstMem).trans (List.mem_singleton.mp secondMem).symm

theorem finite_marked_find_iff (vertices : FiniteListing V) (marked : V → Bool)
    (unique : ∀ first second, marked first = true → marked second = true → first = second) (v : V) :
    vertices.elements.find? marked = some v ↔ marked v = true := by
  constructor
  · exact List.find?_some
  · intro hit
    cases found : vertices.elements.find? marked with
    | none => exact False.elim ((List.find?_eq_none.mp found) v (vertices.complete v) hit)
    | some first =>
      have same := unique first v (List.find?_some found) hit
      exact congrArg some same

def numericPopulationMarkedIndex (classes : FiniteListing I) (counts : I → Nat)
    (marked : I → Bool) : Option (Fin (numericPopulationTotal classes counts)) :=
  (numericPopulationIndexListing classes counts).elements.find?
    (fun v => marked (numericPopulationIndexTag classes counts v))

/-- A numerical at-most-one marker bound suffices for exact optional
label recovery. The return label is found, not chosen by an oracle. -/
theorem numeric_population_marked_index_iff [DecidableEq I] (classes : FiniteListing I)
    (counts : I → Nat) (marked : I → Bool)
    (small : numericPopulationMarkedCount classes counts marked ≤ 1)
    (v : Fin (numericPopulationTotal classes counts)) :
    numericPopulationMarkedIndex classes counts marked = some v ↔
      marked (numericPopulationIndexTag classes counts v) = true := by
  apply finite_marked_find_iff
  intro first second firstHit secondHit
  apply list_small_members_equal
    ((numericPopulationIndexListing classes counts).elements.filter
      (fun v => marked (numericPopulationIndexTag classes counts v)))
  · rw [numeric_population_index_marked_count]
    exact small
  · exact List.mem_filter.mpr ⟨(numericPopulationIndexListing classes counts).complete first, firstHit⟩
  · exact List.mem_filter.mpr ⟨(numericPopulationIndexListing classes counts).complete second, secondHit⟩

theorem numeric_population_index_tag_positive [DecidableEq I] (classes : FiniteListing I)
    (counts : I → Nat) (v : Fin (numericPopulationTotal classes counts)) :
    0 < counts (numericPopulationIndexTag classes counts v) := by
  have positive := finite_listing_positive
    (tagFiberListing (numericPopulationIndexListing classes counts)
      (numericPopulationIndexTag classes counts) (numericPopulationIndexTag classes counts v)) ⟨v, rfl⟩
  rw [numeric_population_index_fiber] at positive
  exact positive

end ReducibleFlow.Formal

