module

public import LNF.Reducible.Types

@[expose] public section

/-! Exact cached type counts and local maintained-state transitions.
A finite registry counts each real vertex once. Local counter arithmetic is
proved equal to recounting; complete graph/DFS update correctness is separate. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

structure LoopCounts where
  selfCount : Nat
  reducibleCount : Nat
  deriving DecidableEq, Repr

theorem loopCounts_ext {left right : LoopCounts} (self : left.selfCount = right.selfCount)
    (reducible : left.reducibleCount = right.reducibleCount) : left = right := by
  cases left
  cases right
  simp_all

def typeIndicator (observed wanted : LoopType) : Nat := if observed = wanted then 1 else 0

def countType : List V → (V → LoopType) → LoopType → Nat
  | [], _, _ => 0
  | v :: rest, types, wanted => typeIndicator (types v) wanted + countType rest types wanted

def typeCounts (vertices : List V) (types : V → LoopType) : LoopCounts :=
  ⟨countType vertices types .self, countType vertices types .reducible⟩

theorem countType_congr (vertices : List V) (left right : V → LoopType) (wanted : LoopType)
    (agree : ∀ v, v ∈ vertices → left v = right v) : countType vertices left wanted = countType vertices right wanted := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    simp only [countType, agree v List.mem_cons_self]
    rw [ih (fun w included => agree w (List.mem_cons_of_mem v included))]

theorem countType_contains_indicator (vertices : List V) (types : V → LoopType) (wanted : LoopType)
    (h : V) (included : h ∈ vertices) : typeIndicator (types h) wanted ≤ countType vertices types wanted := by
  induction vertices with
  | nil => exact False.elim (List.not_mem_nil included)
  | cons v rest ih =>
    rcases List.mem_cons.mp included with same | inside
    · subst h
      simp only [countType]
      omega
    · have bound := ih inside
      simp only [countType]
      omega

theorem countType_zero_iff (vertices : List V) (types : V → LoopType) (wanted : LoopType) :
    countType vertices types wanted = 0 ↔ ∀ v, v ∈ vertices → types v ≠ wanted := by
  constructor
  · intro zero v included same
    have bound := countType_contains_indicator vertices types wanted v included
    simp [zero, typeIndicator, same] at bound
  · intro absent
    induction vertices with
    | nil => rfl
    | cons v rest ih =>
      have atHead := absent v List.mem_cons_self
      have tail := ih (fun w included => absent w (List.mem_cons_of_mem v included))
      simp [countType, typeIndicator, atHead, tail]

structure MaintainedState (V : Type u) where
  headers : V → Option V
  types : V → LoopType
  counts : LoopCounts

def CountsExact (vertices : List V) (state : MaintainedState V) : Prop :=
  state.counts = typeCounts vertices state.types

def maintainedOfCollapse (vertices : List V) (state : CollapseState V) : MaintainedState V :=
  ⟨state.headers, state.types, typeCounts vertices state.types⟩

theorem maintainedOfCollapse_counts_exact (vertices : List V) (state : CollapseState V) :
    CountsExact vertices (maintainedOfCollapse vertices state) := rfl

def countersEmpty (counts : LoopCounts) : Bool :=
  decide (counts.selfCount = 0) && decide (counts.reducibleCount = 0)

theorem countersEmpty_exact (vertices : List V) (state : MaintainedState V) (exactCounts : CountsExact vertices state) :
    countersEmpty state.counts = true ↔ ∀ v, v ∈ vertices → state.types v = .nonheader := by
  change state.counts = typeCounts vertices state.types at exactCounts
  rw [exactCounts]
  simp only [countersEmpty, typeCounts, Bool.and_eq_true, decide_eq_true_eq, countType_zero_iff]
  constructor
  · rintro ⟨notSelf, notReducible⟩ v included
    cases atVertex : state.types v with
    | nonheader => rfl
    | self => exact False.elim (notSelf v included atVertex)
    | reducible => exact False.elim (notReducible v included atVertex)
  · intro empty
    constructor <;> intro v included <;> simp [empty v included]

theorem self_count_positive (vertices : List V) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices)
    (self : state.types h = .self) : 0 < state.counts.selfCount := by
  have lower := countType_contains_indicator vertices state.types .self h included
  change state.counts = typeCounts vertices state.types at exactCounts
  rw [exactCounts]
  simp [typeIndicator, self] at lower
  exact lower

theorem reducible_count_positive (vertices : List V) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices)
    (reducible : state.types h = .reducible) : 0 < state.counts.reducibleCount := by
  have lower := countType_contains_indicator vertices state.types .reducible h included
  change state.counts = typeCounts vertices state.types at exactCounts
  rw [exactCounts]
  simp [typeIndicator, reducible] at lower
  exact lower

variable [DecidableEq V]

def setType (types : V → LoopType) (h : V) (newType : LoopType) (v : V) : LoopType :=
  if v = h then newType else types v

theorem setType_at (types : V → LoopType) (h : V) (newType : LoopType) : setType types h newType h = newType := by
  simp [setType]

theorem setType_elsewhere (types : V → LoopType) (h v : V) (newType : LoopType) (different : v ≠ h) :
    setType types h newType v = types v := by simp [setType, different]

theorem setType_current (types : V → LoopType) (h : V) : setType types h (types h) = types := by
  funext v
  by_cases same : v = h
  · subst v; simp [setType]
  · simp [setType, same]

theorem countType_set_absent (vertices : List V) (types : V → LoopType) (h : V) (newType wanted : LoopType)
    (outside : h ∉ vertices) : countType vertices (setType types h newType) wanted = countType vertices types wanted := by
  apply countType_congr
  intro v included
  apply setType_elsewhere
  intro same
  exact outside (same ▸ included)

/-- Conservation identity for a single registered type replacement. -/
theorem countType_set_balance (vertices : List V) (types : V → LoopType) (h : V) (newType wanted : LoopType)
    (unique : vertices.Nodup) (included : h ∈ vertices) :
    countType vertices (setType types h newType) wanted + typeIndicator (types h) wanted =
      countType vertices types wanted + typeIndicator newType wanted := by
  induction vertices with
  | nil => exact False.elim (List.not_mem_nil included)
  | cons v rest ih =>
    have clean := List.nodup_cons.mp unique
    rcases List.mem_cons.mp included with same | inside
    · subst h
      simp only [countType, setType_at]
      rw [countType_set_absent rest types v newType wanted clean.1]
      omega
    · have different : v ≠ h := by
        intro same
        exact clean.1 (same ▸ inside)
      have balance := ih clean.2 inside
      simp only [countType, setType_elsewhere types h v newType different]
      omega

theorem countType_set_exact (vertices : List V) (types : V → LoopType) (h : V) (newType wanted : LoopType)
    (unique : vertices.Nodup) (included : h ∈ vertices) :
    countType vertices (setType types h newType) wanted =
      countType vertices types wanted - typeIndicator (types h) wanted + typeIndicator newType wanted := by
  have balance := countType_set_balance vertices types h newType wanted unique included
  have positive := countType_contains_indicator vertices types wanted h included
  omega

def transitionCounts (counts : LoopCounts) (oldType newType : LoopType) : LoopCounts :=
  ⟨counts.selfCount - typeIndicator oldType .self + typeIndicator newType .self,
   counts.reducibleCount - typeIndicator oldType .reducible + typeIndicator newType .reducible⟩

theorem transitionCounts_exact (vertices : List V) (types : V → LoopType) (h : V) (newType : LoopType)
    (unique : vertices.Nodup) (included : h ∈ vertices) :
    transitionCounts (typeCounts vertices types) (types h) newType = typeCounts vertices (setType types h newType) := by
  apply loopCounts_ext
  · exact (countType_set_exact vertices types h newType .self unique included).symm
  · exact (countType_set_exact vertices types h newType .reducible unique included).symm

def setLoopType (state : MaintainedState V) (h : V) (newType : LoopType) : MaintainedState V :=
  ⟨state.headers, setType state.types h newType, transitionCounts state.counts (state.types h) newType⟩

theorem setLoopType_counts_exact (vertices : List V) (unique : vertices.Nodup) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices) (newType : LoopType) :
    CountsExact vertices (setLoopType state h newType) := by
  change transitionCounts state.counts (state.types h) newType = typeCounts vertices (setType state.types h newType)
  rw [exactCounts]
  exact transitionCounts_exact vertices state.types h newType unique included

theorem setLoopType_header_frame (state : MaintainedState V) (h : V) (newType : LoopType) :
    (setLoopType state h newType).headers = state.headers := rfl

theorem setLoopType_type_frame (state : MaintainedState V) (h v : V) (newType : LoopType) (different : v ≠ h) :
    (setLoopType state h newType).types v = state.types v := setType_elsewhere state.types h v newType different

theorem transitionCounts_promote_nonheader (counts : LoopCounts) :
    transitionCounts counts .nonheader .reducible = ⟨counts.selfCount, counts.reducibleCount + 1⟩ := by
  simp [transitionCounts, typeIndicator]

theorem transitionCounts_promote_self (counts : LoopCounts) :
    transitionCounts counts .self .reducible = ⟨counts.selfCount - 1, counts.reducibleCount + 1⟩ := by
  simp [transitionCounts, typeIndicator]

theorem transitionCounts_demote (counts : LoopCounts) (selfEdge : Bool) :
    transitionCounts counts .reducible (if selfEdge then .self else .nonheader) =
      ⟨counts.selfCount + (if selfEdge then 1 else 0), counts.reducibleCount - 1⟩ := by
  cases selfEdge <;> simp [transitionCounts, typeIndicator]

def promoteHeader (state : MaintainedState V) (h : V) : MaintainedState V :=
  if state.types h = .reducible then state else setLoopType state h .reducible

def demoteHeader (state : MaintainedState V) (h : V) (selfEdge : Bool) : MaintainedState V :=
  ⟨state.headers, setType state.types h (if selfEdge then .self else .nonheader),
   ⟨state.counts.selfCount + (if selfEdge then 1 else 0), state.counts.reducibleCount - 1⟩⟩

def insertSelf (state : MaintainedState V) (h : V) : MaintainedState V :=
  if state.types h = .nonheader then setLoopType state h .self else state

def removeSelf (state : MaintainedState V) (h : V) : MaintainedState V :=
  if state.types h = .self then setLoopType state h .nonheader else state

theorem promoteHeader_counts_exact (vertices : List V) (unique : vertices.Nodup) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices) :
    CountsExact vertices (promoteHeader state h) := by
  unfold promoteHeader
  split
  · exact exactCounts
  · exact setLoopType_counts_exact vertices unique state exactCounts h included .reducible

theorem demoteHeader_eq_transition (state : MaintainedState V) (h : V) (selfEdge : Bool)
    (wasReducible : state.types h = .reducible) :
    demoteHeader state h selfEdge = setLoopType state h (if selfEdge then .self else .nonheader) := by
  simp only [demoteHeader, setLoopType, wasReducible, transitionCounts_demote]

theorem demoteHeader_counts_exact (vertices : List V) (unique : vertices.Nodup) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices) (selfEdge : Bool)
    (wasReducible : state.types h = .reducible) : CountsExact vertices (demoteHeader state h selfEdge) := by
  rw [demoteHeader_eq_transition state h selfEdge wasReducible]
  exact setLoopType_counts_exact vertices unique state exactCounts h included _

theorem insertSelf_counts_exact (vertices : List V) (unique : vertices.Nodup) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices) :
    CountsExact vertices (insertSelf state h) := by
  unfold insertSelf
  split
  · exact setLoopType_counts_exact vertices unique state exactCounts h included .self
  · exact exactCounts

theorem removeSelf_counts_exact (vertices : List V) (unique : vertices.Nodup) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (h : V) (included : h ∈ vertices) :
    CountsExact vertices (removeSelf state h) := by
  unfold removeSelf
  split
  · exact setLoopType_counts_exact vertices unique state exactCounts h included .nonheader
  · exact exactCounts

/-- Full static R3 representation, before proving dynamic update preservation. -/
structure TypesCountsExact (I : CollapseInputs V) (state : MaintainedState V) (bodies : V → List V) : Prop where
  counts : CountsExact I.vertices state
  reducible : ∀ h, state.types h = .reducible ↔ bodies h ≠ []
  self : ∀ h, state.types h = .self ↔ I.edge h h = true ∧ bodies h = []

theorem collapse_types_counts_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    TypesCountsExact I (maintainedOfCollapse I.vertices state) state.bodies := by
  refine ⟨rfl, ?_, ?_⟩
  · exact (collapse_type_invariant I registered unique success).reducibleExact
  · intro h
    have classified := collapse_types_exact I registered unique success h
    change state.types h = .self ↔ I.edge h h = true ∧ state.bodies h = []
    rw [classified]
    cases state.bodies h <;> cases I.edge h h <;> simp

end LNF.Reducible