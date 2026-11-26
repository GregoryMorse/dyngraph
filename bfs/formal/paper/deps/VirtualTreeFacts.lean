module
public import VirtualParentWrites

@[expose] public section

/-! Derive node presence and dummy-root conditions from the concrete field
invariant. These facts justify subsequent indexed tree operations. -/
namespace DynamicLexBFS.VirtualTreeFacts
open VirtualTree
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem raw_child_ne_root (r : α) (state : State α) (hm : Model r state) (v p : α)
    (hp : state.parent v = some p) : v ≠ r := by
  intro he
  subst v
  rw [hm.root_parent] at hp
  cases hp

omit [DecidableEq α] in
theorem nonroot_flag (r : α) (state : State α) (hm : Model r state) (v p : α)
    (hp : state.parent v = some p) (hpr : p ≠ r) : state.rootEdge v = false := by
  cases he : state.rootEdge v with
  | false => rfl
  | true => exact False.elim (hpr (Option.some.inj (hp.symm.trans (hm.real_root v he))))

omit [DecidableEq α] in
theorem level_presence (r : α) (state : State α) (hm : Model r state) (v : α) (d : Nat)
    (hv : state.level v = some d) : state.present v = true := (hm.level_present v).mp ⟨d,hv⟩

theorem none_dummy (r : α) (state : State α) (hm : Model r state) (v : α)
    (hvr : v ≠ r) (hv : state.present v = true) (hp : parent r state v = none) :
    state.parent v = some r ∧ state.rootEdge v = false := by
  obtain ⟨q,hq⟩ := hm.present_parent v hvr hv
  have hqr : q = r := by
    by_cases he : q = r
    · exact he
    · have hh : parent r state v = some q := (raw_nonroot r state v q he).mpr hq
      rw [hp] at hh
      cases hh
  subst q
  refine ⟨hq,?_⟩
  cases he : state.rootEdge v with
  | false => rfl
  | true =>
    have hh := (raw_root r state hm v).mpr he
    rw [hp] at hh
    cases hh

theorem flag_preserves_true (flags : α → Bool) (v w : α) (hw : flags w = true) :
    writeFlag flags v true w = true := by
  by_cases he : w = v <;> simp [writeFlag,he,hw]

end DynamicLexBFS.VirtualTreeFacts
