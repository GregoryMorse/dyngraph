module
public import CircularIndexAppend

@[expose] public section

/-! Removal reads the maintained vertex index, removes that index entry,
and then unlinks and clears the selected node. Payloads and the allocation
frontier are retained. The theorem supplies no replacement index or node. -/
namespace DynamicLexBFS.CircularIndexErase
open CircularIndex
variable {ρ α : Type} [DecidableEq ρ] [DecidableEq α]

def removed (state : State ρ α) (p : ρ) (v : α) (nodes : CircularFamily.State ρ Nat) : State ρ α :=
  ⟨nodes,putIndex state.index p v none,state.payload,put state.counts p (state.counts p-1),state.nextId⟩

def erase (state : State ρ α) (p : ρ) (v : α) : State ρ α × Nat :=
  match state.index p v with
  | none => (state,1)
  | some h =>
    let stripped := removed state p v state.nodes
    let cut := CircularFamily.erase stripped.nodes p h
    (⟨cut.1,stripped.index,stripped.payload,stripped.counts,stripped.nextId⟩,cut.2+4)

omit [DecidableEq α] in
theorem old_member (rows : ρ → List Nat) (p q : ρ) (h k : Nat) (pre post : List Nat)
    (hr : rows p = pre ++ h :: post)
    (hk : k ∈ CircularFamily.replace rows p (pre ++ post) q) : k ∈ rows q := by
  by_cases hq : q = p
  · subst q
    have hh : k ∈ pre ++ post := by simpa only [CircularFamily.replace,ite_true] using hk
    rw [hr]
    rcases List.mem_append.mp hh with hp | hp
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem h hp)
  · simpa only [CircularFamily.replace,ite_eq_right hq] using hk

theorem coherent (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (h : Nat) (pre post : List Nat) (nodes : CircularFamily.State ρ Nat)
    (hi : state.index p v = some h) (hr : rows p = pre ++ h :: post) :
    ∀ q w k, (removed state p v nodes).index q w = some k ↔
      k ∈ CircularFamily.replace rows p (pre ++ post) q ∧ (removed state p v nodes).payload k = some w := by
  intro q w k
  have hv := (hm.coherent p v h).mp hi
  change putIndex state.index p v none q w = some k ↔
    k ∈ CircularFamily.replace rows p (pre ++ post) q ∧ state.payload k = some w
  rw [CircularIndexAppend.index_at]
  by_cases hkey : q = p ∧ w = v
  · obtain ⟨hq,hw⟩ := hkey
    subst q
    subst w
    rw [ite_eq_left ⟨rfl,rfl⟩]
    constructor
    · intro he
      cases he
    · rintro ⟨hk,hd⟩
      have hold := old_member rows p p h k pre post hr hk
      have he : k = h := payload_unique state rows hm p k h v hold hv.1 hd hv.2
      subst k
      exact False.elim (CircularFamily.removed_absent state.nodes rows p h pre post hm.family hr p hk)
  · rw [ite_eq_right hkey]
    constructor
    · intro hx
      have hk := (hm.coherent q w k).mp hx
      refine ⟨?_,hk.2⟩
      by_cases hq : q = p
      · subst q
        have hw : w ≠ v := fun he => hkey ⟨rfl,he⟩
        have hkh : k ≠ h := by
          intro he
          subst k
          exact hw (Option.some.inj (hk.2.symm.trans hv.2))
        simp only [CircularFamily.replace,ite_true]
        rw [hr] at hk
        rcases List.mem_append.mp hk.1 with hp | hp
        · exact List.mem_append_left _ hp
        · rcases List.mem_cons.mp hp with he | hp
          · exact False.elim (hkh he)
          · exact List.mem_append_right _ hp
      · simpa only [CircularFamily.replace,ite_eq_right hq] using hk.1
    · rintro ⟨hk,hd⟩
      exact (hm.coherent q w k).mpr ⟨old_member rows p q h k pre post hr hk,hd⟩

theorem metadata_model (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (h : Nat) (pre post : List Nat) (nodes : CircularFamily.State ρ Nat)
    (hi : state.index p v = some h) (hr : rows p = pre ++ h :: post)
    (hn : CircularFamily.Model nodes (CircularFamily.replace rows p (pre ++ post)))
    (hz : CircularNull.Null nodes.heap (CircularFamily.replace rows p (pre ++ post))) :
    Model (removed state p v nodes) (CircularFamily.replace rows p (pre ++ post)) := by
  refine ⟨hn,hz,?_,?_,coherent state rows hm p v h pre post nodes hi hr,?_,hm.future_data⟩
  · intro q k hk
    exact hm.bounded q k (old_member rows p q h k pre post hr hk)
  · intro q
    by_cases hq : q = p
    · subst q
      have hs := hm.sizes p
      rw [hr] at hs
      simp only [removed,put,CircularFamily.replace,ite_true]
      simp only [List.length_append,List.length_cons] at hs ⊢
      omega
    · simpa only [removed,put,ite_eq_right hq,CircularFamily.replace] using hm.sizes q
  · intro q k hk
    exact hm.live_data q k (old_member rows p q h k pre post hr hk)

theorem erase_run (state : State ρ α) (p : ρ) (v : α) (h : Nat) (hi : state.index p v = some h) :
    erase state p v = (removed state p v (CircularFamily.erase state.nodes p h).1,
      (CircularFamily.erase state.nodes p h).2+4) := by
  simp only [erase,hi]
  rfl

theorem known_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (h : Nat) (pre post : List Nat)
    (hi : state.index p v = some h) (hr : rows p = pre ++ h :: post) :
    Model (erase state p v).1 (CircularFamily.replace rows p (pre ++ post)) ∧
      (erase state p v).1.index p v = none ∧
      ((erase state p v).1.nodes.heap.next h = none ∧ (erase state p v).1.nodes.heap.prev h = none) ∧
      (erase state p v).2 ≤ 15 := by
  have hc := CircularFamily.erase_correct_cost state.nodes rows p h pre post hm.family hr
  have hz := CircularNull.erase_null state.nodes rows p h pre post hm.family hm.inactive hr
  rw [erase_run state p v h hi]
  refine ⟨metadata_model state rows hm p v h pre post _ hi hr hc.1 hz,
    put_index_same state.index p v none,hc.2.1,?_⟩
  have hb := hc.2.2
  omega

theorem correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (hi : state.index p v ≠ none) :
    ∃ h pre post, state.index p v = some h ∧ rows p = pre ++ h :: post ∧
      Model (erase state p v).1 (CircularFamily.replace rows p (pre ++ post)) ∧
      (erase state p v).1.index p v = none ∧
      ((erase state p v).1.nodes.heap.next h = none ∧ (erase state p v).1.nodes.heap.prev h = none) ∧
      (erase state p v).2 ≤ 15 := by
  cases hx : state.index p v with
  | none => exact False.elim (hi hx)
  | some h =>
    have hh := (hm.coherent p v h).mp hx
    obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp hh.1
    exact ⟨h,pre,post,rfl,hr,known_correct_cost state rows hm p v h pre post hx hr⟩

end DynamicLexBFS.CircularIndexErase
