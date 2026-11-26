module
public import CircularFrame

@[expose] public section

/-! Multiple owned circular lists share one optional-link heap. Owners and
node handles have separate types. Row lists specify contents; the programs
read an indexed head and execute the pointer edits without reading rows. -/
namespace DynamicLexBFS.CircularFamily
variable {ρ κ : Type} [DecidableEq ρ] [DecidableEq κ]

structure State (ρ κ : Type) where
  heap : CircularStore.Heap κ
  heads : ρ → Option κ

def view (state : State ρ κ) (p : ρ) : CircularStore.State κ := ⟨state.heap,state.heads p⟩

def empty : State ρ κ := ⟨⟨fun _ => none,fun _ => none⟩,fun _ => none⟩

def Apart (rows : ρ → List κ) : Prop := ∀ p q, p ≠ q → ∀ v ∈ rows p, v ∉ rows q

structure Model (state : State ρ κ) (rows : ρ → List κ) : Prop where
  lists : ∀ p, CircularStore.Model (view state p) (rows p)
  apart : Apart rows

omit [DecidableEq ρ] [DecidableEq κ] in
theorem empty_model : Model (empty : State ρ κ) (fun _ => []) := by
  refine ⟨fun _ => rfl,?_⟩
  intro p q _ v hv
  simp at hv

def replace (rows : ρ → List κ) (p : ρ) (xs : List κ) : ρ → List κ :=
  fun q => if q = p then xs else rows q

def runOn {β : Type} (program : CircularProgram.Program κ β) (state : State ρ κ) (p : ρ) : State ρ κ × Nat :=
  let out := CircularProgram.run program (view state p)
  (⟨out.2.1.heap,fun q => if q = p then out.2.1.head else state.heads q⟩,out.2.2+2)

def append (state : State ρ κ) (p : ρ) (v : κ) : State ρ κ × Nat :=
  runOn (CircularProgram.append v) state p

def erase (state : State ρ κ) (p : ρ) (v : κ) : State ρ κ × Nat :=
  runOn (CircularProgram.erase v) state p

theorem selected_view {β : Type} (program : CircularProgram.Program κ β) (state : State ρ κ) (p : ρ) :
    view (runOn program state p).1 p = (CircularProgram.run program (view state p)).2.1 := by
  simp [view,runOn]

theorem other_view {β : Type} (program : CircularProgram.Program κ β) (state : State ρ κ) (p q : ρ)
    (hq : q ≠ p) :
    view (runOn program state p).1 q =
      ⟨(CircularProgram.run program (view state p)).2.1.heap,state.heads q⟩ := by
  simp [view,runOn,hq]

omit [DecidableEq κ] in
theorem replace_apart (rows : ρ → List κ) (p : ρ) (xs : List κ) (ha : Apart rows)
    (hf : ∀ v ∈ xs, ∀ q, q ≠ p → v ∉ rows q) : Apart (replace rows p xs) := by
  intro q t hqt v hv ht
  by_cases hq : q = p
  · subst q
    have hvs : v ∈ xs := by simpa only [replace,ite_true] using hv
    have hvt : v ∈ rows t := by simpa only [replace,ite_eq_right (Ne.symm hqt)] using ht
    exact hf v hvs t (Ne.symm hqt) hvt
  · by_cases htq : t = p
    · subst t
      have hvs : v ∈ xs := by simpa only [replace,ite_true] using ht
      have hvq : v ∈ rows q := by simpa only [replace,ite_eq_right hq] using hv
      exact hf v hvs q hq hvq
    · exact ha q t hqt v (by simpa only [replace,ite_eq_right hq] using hv)
        (by simpa only [replace,ite_eq_right htq] using ht)

theorem append_correct_cost (state : State ρ κ) (rows : ρ → List κ) (p : ρ) (v : κ)
    (hm : Model state rows) (hf : ∀ q, v ∉ rows q) :
    Model (append state p v).1 (replace rows p (rows p ++ [v])) ∧ (append state p v).2 ≤ 8 := by
  have hc := CircularAppend.correct_cost (view state p) (rows p) v (hm.lists p) (hf p)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro q
    by_cases hq : q = p
    · subst q
      change CircularStore.Model (view (runOn (CircularProgram.append v) state p).1 p)
        (replace rows p (rows p ++ [v]) p)
      rw [selected_view]
      simpa only [replace,ite_true] using hc.1
    · change CircularStore.Model (view (runOn (CircularProgram.append v) state p).1 q)
        (replace rows p (rows p ++ [v]) q)
      rw [other_view _ state p q hq]
      simp only [replace,ite_eq_right hq]
      exact CircularFrame.append_frame (view state p) (rows p) (rows q) (state.heads q) v
        (hm.lists p) (hm.lists q) (hm.apart p q (Ne.symm hq)) (hf q)
  · apply replace_apart rows p (rows p ++ [v]) hm.apart
    intro a ha q hq
    rcases List.mem_append.mp ha with ha | ha
    · exact hm.apart p q (Ne.symm hq) a ha
    · have he : a = v := List.mem_singleton.mp ha
      simpa only [he] using hf q
  · change (CircularProgram.run (CircularProgram.append v) (view state p)).2.2+2 ≤ 8
    rw [hc.2]
    split <;> omega

theorem erase_correct_cost (state : State ρ κ) (rows : ρ → List κ) (p : ρ) (v : κ) (pre post : List κ)
    (hm : Model state rows) (hr : rows p = pre ++ v :: post) :
    Model (erase state p v).1 (replace rows p (pre ++ post)) ∧
      ((erase state p v).1.heap.next v = none ∧ (erase state p v).1.heap.prev v = none) ∧
      (erase state p v).2 ≤ 11 := by
  have hp : CircularStore.Model (view state p) (pre ++ v :: post) := by rw [← hr]; exact hm.lists p
  have hc := CircularRemove.correct_cost (view state p) v pre post hp
  refine ⟨⟨?_,?_⟩,hc.2.1,?_⟩
  · intro q
    by_cases hq : q = p
    · subst q
      change CircularStore.Model (view (runOn (CircularProgram.erase v) state p).1 p)
        (replace rows p (pre ++ post) p)
      rw [selected_view]
      simpa only [replace,ite_true] using hc.1
    · change CircularStore.Model (view (runOn (CircularProgram.erase v) state p).1 q)
        (replace rows p (pre ++ post) q)
      rw [other_view _ state p q hq]
      simp only [replace,ite_eq_right hq]
      exact CircularFrame.erase_frame (view state p) pre post (rows q) (state.heads q) v hp
        (hm.lists q) (by simpa only [hr] using hm.apart p q (Ne.symm hq))
  · apply replace_apart rows p (pre ++ post) hm.apart
    intro a ha q hq
    have hold : a ∈ rows p := by
      rw [hr]
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem v ha)
    exact hm.apart p q (Ne.symm hq) a hold
  · change (CircularProgram.run (CircularProgram.erase v) (view state p)).2.2+2 ≤ 11
    have hb := hc.2.2
    omega

omit [DecidableEq κ] in
theorem removed_absent (state : State ρ κ) (rows : ρ → List κ) (p : ρ) (v : κ) (pre post : List κ)
    (hm : Model state rows) (hr : rows p = pre ++ v :: post) :
    ∀ q, v ∉ replace rows p (pre ++ post) q := by
  have hn := CircularStore.model_nodup _ _ (hm.lists p)
  rw [hr] at hn
  have hs := List.nodup_append.mp hn
  have hvpre : v ∉ pre := fun hv => hs.2.2 v hv v (by simp) rfl
  have hvpost : v ∉ post := (List.nodup_cons.mp hs.2.1).1
  intro q
  by_cases hq : q = p
  · subst q
    simp only [replace,ite_true,List.mem_append,not_or]
    exact ⟨hvpre,hvpost⟩
  · have hold : v ∈ rows p := by rw [hr]; simp
    simpa only [replace,ite_eq_right hq] using hm.apart p q (Ne.symm hq) v hold

end DynamicLexBFS.CircularFamily
