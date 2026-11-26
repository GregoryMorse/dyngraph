module
public import CircularIndex

@[expose] public section

/-! Appending by vertex value computes its handle from the maintained
frontier, initializes the node fields and updates the vertex index. The
selected count includes lookup, frontier, record and index bookkeeping;
allocation/recycling and expected dictionary time require a later model. -/
namespace DynamicLexBFS.CircularIndexAppend
open CircularIndex
variable {ρ α : Type} [DecidableEq ρ] [DecidableEq α]

def rowsAfter (rows : ρ → List Nat) (p : ρ) (h : Nat) : ρ → List Nat :=
  CircularFamily.replace rows p (rows p ++ [h])

def allocated (state : State ρ α) (p : ρ) (v : α) (nodes : CircularFamily.State ρ Nat) : State ρ α :=
  ⟨nodes,putIndex state.index p v (some state.nextId),
    put state.payload state.nextId (some v),put state.counts p (state.counts p+1),state.nextId+1⟩

def append (state : State ρ α) (p : ρ) (v : α) : State ρ α × Nat :=
  match state.index p v with
  | some _ => (state,1)
  | none =>
    let h := state.nextId
    let initialized : CircularFamily.State ρ Nat :=
      ⟨CircularProgram.clearHeap state.nodes.heap h,state.nodes.heads⟩
    let created := allocated state p v initialized
    let added := CircularFamily.append created.nodes p h
    (⟨added.1,created.index,created.payload,created.counts,created.nextId⟩,added.2+10)

omit [DecidableEq α] in
theorem mem_rows (rows : ρ → List Nat) (p q : ρ) (fresh h : Nat) :
    h ∈ rowsAfter rows p fresh q ↔ h ∈ rows q ∨ q = p ∧ h = fresh := by
  by_cases hq : q = p
  · subst q
    simp [rowsAfter,CircularFamily.replace]
  · simp [rowsAfter,CircularFamily.replace,hq]

theorem index_at (index : ρ → α → Option Nat) (p q : ρ) (v w : α) (handle : Option Nat) :
    putIndex index p v handle q w = if q = p ∧ w = v then handle else index q w := by
  by_cases hq : q = p <;> by_cases hw : w = v <;> simp [putIndex,put,hq,hw]

theorem old_payload (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p q : ρ) (v : α) (nodes : CircularFamily.State ρ Nat) (h : Nat) (hh : h ∈ rows q) :
    (allocated state p v nodes).payload h = state.payload h := by
  have hn : h ≠ state.nextId := Nat.ne_of_lt (hm.bounded q h hh)
  simp only [allocated,put,ite_eq_right hn]

theorem coherent (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (nodes : CircularFamily.State ρ Nat) (hv : state.index p v = none) :
    ∀ q w h, (allocated state p v nodes).index q w = some h ↔
      h ∈ rowsAfter rows p state.nextId q ∧ (allocated state p v nodes).payload h = some w := by
  intro q w h
  change putIndex state.index p v (some state.nextId) q w = some h ↔ _
  rw [index_at]
  by_cases hkey : q = p ∧ w = v
  · obtain ⟨hq,hw⟩ := hkey
    subst q
    subst w
    rw [ite_eq_left ⟨rfl,rfl⟩]
    constructor
    · intro he
      have hh : h = state.nextId := (Option.some.inj he).symm
      subst h
      refine ⟨(mem_rows rows p p state.nextId state.nextId).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
      simp [allocated,put]
    · rintro ⟨hh,hd⟩
      rcases (mem_rows rows p p state.nextId h).mp hh with hold | hnew
      · have hdata : state.payload h = some v := by rw [← old_payload state rows hm p p v nodes h hold]; exact hd
        exact False.elim (((lookup_none state rows hm p v).mp hv) h hold hdata)
      · exact congrArg some hnew.2.symm
  · rw [ite_eq_right hkey]
    constructor
    · intro hi
      have hh := (hm.coherent q w h).mp hi
      refine ⟨(mem_rows rows p q state.nextId h).mpr (Or.inl hh.1),?_⟩
      rw [old_payload state rows hm p q v nodes h hh.1]
      exact hh.2
    · rintro ⟨hh,hd⟩
      rcases (mem_rows rows p q state.nextId h).mp hh with hold | hnew
      · apply (hm.coherent q w h).mpr
        refine ⟨hold,?_⟩
        rw [← old_payload state rows hm p q v nodes h hold]
        exact hd
      · obtain ⟨rfl,rfl⟩ := hnew
        have he : v = w := Option.some.inj (by simpa only [allocated,put,ite_true] using hd)
        exact False.elim (hkey ⟨rfl,he.symm⟩)

theorem metadata_model (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (nodes : CircularFamily.State ρ Nat) (hv : state.index p v = none)
    (hn : CircularFamily.Model nodes (rowsAfter rows p state.nextId))
    (hnull : CircularNull.Null nodes.heap (rowsAfter rows p state.nextId)) :
    Model (allocated state p v nodes) (rowsAfter rows p state.nextId) := by
  refine ⟨hn,hnull,?_,?_,coherent state rows hm p v nodes hv,?_,?_⟩
  · intro q h hh
    change h < state.nextId+1
    rcases (mem_rows rows p q state.nextId h).mp hh with hold | hnew
    · have hb := hm.bounded q h hold
      omega
    · omega
  · intro q
    by_cases hq : q = p
    · subst q
      simp only [allocated,put,ite_true,rowsAfter,CircularFamily.replace,List.length_append,
        List.length_singleton,hm.sizes p]
    · simp only [allocated,put,ite_eq_right hq,rowsAfter,CircularFamily.replace,hm.sizes q]
  · intro q h hh
    rcases (mem_rows rows p q state.nextId h).mp hh with hold | hnew
    · obtain ⟨w,hw⟩ := hm.live_data q h hold
      refine ⟨w,?_⟩
      rw [old_payload state rows hm p q v nodes h hold]
      exact hw
    · obtain ⟨_,rfl⟩ := hnew
      exact ⟨v,by simp [allocated,put]⟩
  · intro h hh
    have hbound : state.nextId ≤ h := by change state.nextId+1 ≤ h at hh; omega
    have hne : h ≠ state.nextId := by change state.nextId+1 ≤ h at hh; omega
    simpa only [allocated,put,ite_eq_right hne] using hm.future_data h hbound

theorem append_run (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (hv : state.index p v = none) :
    append state p v =
      (allocated state p v (CircularFamily.append state.nodes p state.nextId).1,
        (CircularFamily.append state.nodes p state.nextId).2+10) := by
  have hf := fresh_fields state rows hm
  have hc := CircularNull.clear_identity state.nodes.heap state.nextId hf.1 hf.2
  simp only [append,hv,hc]
  rfl

theorem correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (hv : state.index p v = none) :
    Model (append state p v).1 (rowsAfter rows p state.nextId) ∧
      (append state p v).1.index p v = some state.nextId ∧ (append state p v).2 ≤ 18 := by
  have hc := CircularFamily.append_correct_cost state.nodes rows p state.nextId hm.family (fresh_handle state rows hm)
  have hn := CircularNull.append_null state.nodes rows p state.nextId hm.family hm.inactive
  rw [append_run state rows hm p v hv]
  refine ⟨metadata_model state rows hm p v _ hv hc.1 hn,?_,?_⟩
  · exact put_index_same state.index p v (some state.nextId)
  · have hb := hc.2
    omega

end DynamicLexBFS.CircularIndexAppend
