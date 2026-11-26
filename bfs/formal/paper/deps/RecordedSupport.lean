module
public import StoredCutForest

@[expose] public section

/-! Every recorded event has at least one vertex in its subtree. This is
derived from actual recording and is preserved by leaf permutations; it
ensures that an empty cut group cannot conceal a recorded future event. -/
namespace DynamicLexBFS.RecordedSupport
open History
variable {α : Type}

def Supported : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ _ _ left right =>
      vertices left ++ vertices right ≠ [] ∧ Supported left ∧ Supported right

theorem supported_equiv {left right : Tree α} (he : Equiv left right) :
    Supported left ↔ Supported right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | @branch k t cache left left' right right' hl hr ihl ihr =>
    have hv := perm_nil_iff (hl.vertices.append hr.vertices)
    constructor
    · rintro ⟨hne,hsleft,hsright⟩
      exact ⟨fun h => hne (hv.mpr h),ihl.mp hsleft,ihr.mp hsright⟩
    · rintro ⟨hne,hsleft,hsright⟩
      exact ⟨fun h => hne (hv.mp h),ihl.mpr hsleft,ihr.mpr hsright⟩

theorem refine_supported (p : α) (time : Nat) (A : α → Bool) (h : Tree α)
    (hs : Supported h) : Supported (refine p time A h) := by
  induction h with
  | cell C =>
    by_cases hh : C.filter A = []
    · simp [refine,MemberLists.record,hh,embed,Supported]
    · simp [refine,MemberLists.record,hh,embed,Supported,vertices]
  | done _ _ => trivial
  | branch _ _ _ left right ihl ihr =>
    have hp := perm_nil_iff ((refine_vertices p time A left).append (refine_vertices p time A right))
    exact ⟨fun h => hs.1 (hp.mp h),ihl hs.2.1,ihr hs.2.2⟩

theorem pop_supported [DecidableEq α] (v : α) (time : Nat) (h : Tree α)
    (hs : Supported h) : Supported (pop v time h) := by
  induction h with
  | cell C =>
    by_cases hv : v ∈ C
    · by_cases he : C.erase v = [] <;> simp [pop,hv,he,Supported,vertices]
    · simp [pop,hv,Supported]
  | done _ _ => trivial
  | branch _ _ _ left right ihl ihr =>
    have hp := perm_nil_iff ((pop_vertices v time left).append (pop_vertices v time right))
    exact ⟨fun h => hs.1 (hp.mp h),ihl hs.2.1,ihr hs.2.2⟩

theorem run_supported [DecidableEq α] (E : α → α → Bool) (vs : List α) (h : Tree α)
    (time : Nat) (hs : Supported h) : Supported (run E time vs h) := by
  induction vs generalizing h time with
  | nil => exact hs
  | cons v vs ih =>
    exact ih (step E v time h) (time+1) (refine_supported v time (E v) _ (pop_supported v time h hs))

theorem initial_supported [DecidableEq α] (r : α) (V : List α) : Supported (Size.initial r V) := by
  unfold Size.initial
  split <;> simp [Supported,vertices]

theorem recorded_supported [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α)
    (stored : Tree α) (he : Equiv stored (run E 1 order (Size.initial r V))) : Supported stored :=
  supported_equiv he |>.mpr (run_supported E order _ 1 (initial_supported r V))

end DynamicLexBFS.RecordedSupport
