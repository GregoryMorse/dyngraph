module
public import PaperInertState
public import PaperPositionOps

@[expose] public section

/-! S02.correct / LEX:lem:noop / LEX:thm:correct. Registered-endpoint
frontend using an arc-status query and cached endpoint positions. The old
order is a proof index only; no runtime branch traverses that ghost list.
The active branch is exactly the existing stored cut/correct/resume program. -/
namespace DynamicLexBFS.PaperFrontend
open History Completion PaperReplayAgreement PaperInertState
variable {α : Type} [DecidableEq α]

structure Probe where
  idle : Bool
  words : Nat
  positionReads : Nat

/-- Scalar/control allowances exclude ADT-internal query work. The caller
pays one arc-status query; this code issues at most two position queries. -/
def probe (ins oldArc : Bool) (position : PositionStore.Store α) (x y : α) : Probe :=
  if oldArc = ins then ⟨true,12,0⟩ else
    match position x with
    | none => ⟨true,20,1⟩
    | some T => match position y with
      | none => ⟨false,28,2⟩
      | some S => ⟨decide (S ≤ T),32,2⟩

omit [DecidableEq α] in
theorem probe_metrics (ins oldArc : Bool) (position : PositionStore.Store α) (x y : α) :
    (probe ins oldArc position x y).words+32 ≤ 64 ∧
      1+(probe ins oldArc position x y).positionReads ≤ 3 := by
  unfold probe
  split
  · decide
  · split
    · decide
    · split
      · decide
      · change (32 : Nat)+32 ≤ 64 ∧ 1+2 ≤ 3
        decide

omit [DecidableEq α] in
theorem probe_present (ins oldArc : Bool) (position : PositionStore.Store α) (x y : α) (T : Nat)
    (ha : oldArc ≠ ins) (hx : position x = some T) :
    (probe ins oldArc position x y).idle = PrefixVisited.prefixFlag position T y := by
  cases hy : position y <;> simp only [probe,ite_eq_right ha,hx,hy,PrefixVisited.prefixFlag]

omit [DecidableEq α] in
theorem probe_self_idle (ins oldArc : Bool) (position : PositionStore.Store α) (x : α) :
    (probe ins oldArc position x x).idle = true := by
  by_cases ha : oldArc = ins
  · simp only [probe,ite_eq_left ha]
  · cases hx : position x with
    | none => simp only [probe,ite_eq_right ha,hx]
    | some T =>
      rw [probe_present ins oldArc position x x T ha hx]
      simpa only [PrefixVisited.prefixFlag,hx] using
        (decide_eq_true_eq.mpr (Nat.le_refl T) : decide (T ≤ T) = true)

omit [DecidableEq α] in
theorem probe_unselected_idle (ins oldArc : Bool) (position : PositionStore.Store α) (x y : α)
    (hx : position x = none) : (probe ins oldArc position x y).idle = true := by
  unfold probe
  split
  · rfl
  · simp only [hx]

omit [DecidableEq α] in
theorem probe_backward_idle (ins oldArc : Bool) (position : PositionStore.Store α) (x y : α)
    (S T : Nat) (hx : position x = some T) (hy : position y = some S) (hst : S ≤ T) :
    (probe ins oldArc position x y).idle = true := by
  unfold probe
  split
  · rfl
  · simpa only [hx,hy] using (decide_eq_true_eq.mpr hst : decide (S ≤ T) = true)

theorem model_positions_bounded (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) :
    PaperPositionOps.Within V.length state.base.base.core.globalOrder.position := by
  have ho := hm.core.core.core.core.rooted
  have hne : order ≠ [] := by intro hz; have hh := ho.1; simp [hz] at hh
  have hready := ready_prefix E r V order hr hn hne ho.2.2.2
  apply PaperPositionOps.positions_within V.length _ order hm.core.core.core.core.globalOrder.2.1
  exact ho.2.1.length_le_of_subset hready.subset

theorem pivot_prefix (indexed : GlobalOrder.State α) (pre post : List α) (x y : α)
    (hm : GlobalOrder.Model indexed (pre ++ x :: post)) :
    PrefixVisited.prefixFlag indexed.position ((indexed.position x).getD 0) y = true ↔ y ∈ pre ++ [x] := by
  have ht := GlobalOrder.pivot_position indexed pre post x hm
  have hp : PrefixVisited.Positions indexed.position ((pre ++ [x]) ++ post) := by
    simpa only [List.append_assoc,List.singleton_append] using hm.2.1
  have hn : ((pre ++ [x]) ++ post).Nodup := by
    simpa only [List.append_assoc,List.singleton_append] using GlobalOrder.model_nodup indexed _ hm
  have hh := PrefixVisited.prefix_seen indexed.position ((pre ++ [x]) ++ post)
    (pre ++ [x]).length hp hn
  have hy := hh y
  rw [List.take_left] at hy
  simpa only [ht,Option.getD_some,List.length_append,List.length_singleton] using hy

theorem idle_ahead (ins : Bool) (E : α → α → Bool) (x y : α)
    (indexed : GlobalOrder.State α) (order : List α) (hm : GlobalOrder.Model indexed order)
    (hidle : (probe ins (E x y) indexed.position x y).idle = true) :
    Ahead E (Dynamic.update ins E x y) [] order := by
  by_cases ha : E x y = ins
  · rw [unchanged_graph ins E x y ha]
    have hrefl : ∀ seen todo : List α, Ahead E E seen todo := by
      intro seen todo
      induction todo generalizing seen with
      | nil => trivial
      | cons p ps ih => exact ⟨fun _ _ => rfl,ih _⟩
    exact hrefl [] order
  · cases hx : indexed.position x with
    | none =>
      have hnot : x ∉ order := by
        intro hmem
        have hp := hm.2.1 x
        rw [ite_eq_left hmem,hx] at hp
        cases hp
      exact ignored_ahead ins E x y [] order (ignored_unselected x y order hnot)
    | some T =>
      have hflag := (probe_present ins (E x y) indexed.position x y T ha hx).symm.trans hidle
      apply ignored_ahead ins E x y [] order
      intro pre post he
      have hseg : GlobalOrder.Model indexed (pre ++ x :: post) := by rw [← he]; exact hm
      have hf : PrefixVisited.prefixFlag indexed.position ((indexed.position x).getD 0) y = true := by
        simpa only [hx,Option.getD_some] using hflag
      simpa only [List.nil_append] using (pivot_prefix indexed pre post x y hseg).mp hf

theorem active_segment (ins : Bool) (E : α → α → Bool) (x y : α)
    (indexed : GlobalOrder.State α) (order : List α) (hm : GlobalOrder.Model indexed order)
    (hactive : (probe ins (E x y) indexed.position x y).idle = false) :
    ∃ pre post, order = pre ++ x :: post ∧ E x y = !ins ∧ y ∉ pre ++ [x] := by
  have ha : E x y ≠ ins := by
    intro he
    have hbad : true = false := by simpa only [probe,ite_eq_left he] using hactive
    cases hbad
  have hopp : E x y = !ins := by cases ins <;> cases h : E x y <;> simp_all
  cases hx : indexed.position x with
  | none =>
    have hbad : true = false := by simpa only [probe,ite_eq_right ha,hx] using hactive
    cases hbad
  | some T =>
    have hmem : x ∈ order := by
      by_cases hyes : x ∈ order
      · exact hyes
      · have hp := hm.2.1 x
        rw [ite_eq_right hyes,hx] at hp
        cases hp
    obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hmem
    have hseg : GlobalOrder.Model indexed (pre ++ x :: post) := by rw [← he]; exact hm
    have hflag := (probe_present ins (E x y) indexed.position x y T ha hx).symm.trans hactive
    refine ⟨pre,post,he,hopp,?_⟩
    intro hy
    have hf := (pivot_prefix indexed pre post x y hseg).mpr hy
    rw [hx,Option.getD_some,hflag] at hf
    cases hf

def dispatch (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state) (succ pred : α → List α) :
    Option (CircularRawUpdate.Result α) :=
  if (probe ins (E x y) state.base.base.core.globalOrder.position x y).idle = true then none else
    some (CircularRawUpdate.update state (PaperLexCore.model_supported E r V order state hm)
      ins x y r succ pred)

def stateAfter (old : PaperLexCore.State α) : Option (CircularRawUpdate.Result α) → PaperLexCore.State α
  | none => old
  | some changed => changed.state

theorem dispatch_independent_order (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V left right : List α) (state : PaperLexCore.State α)
    (hl : PaperLexCore.Model E r V left state) (hr : PaperLexCore.Model E r V right state)
    (succ pred : α → List α) :
    dispatch ins E r x y V left state hl succ pred = dispatch ins E r x y V right state hr succ pred := rfl

theorem dispatch_correct (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hxy : x ∈ V ∧ y ∈ V)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v = true)
    (hc : Closed (Dynamic.update ins E x y) V) :
    match dispatch ins E r x y V order state hm succ pred with
    | none => PaperLexCore.Model (Dynamic.update ins E x y) r V order state ∧
        run E 1 order (Size.initial r V) = run (Dynamic.update ins E x y) 1 order (Size.initial r V)
    | some changed => ∃ pre post, order = pre ++ x :: post ∧
        PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ changed.suffix) changed.state ∧
        (CertificateFootprint.allocated changed.state.base.base.core.machine.base.certificate).length ≤
          2*(V.length+Size.arcs (Dynamic.update ins E x y) V)+3 ∧
        changed.deleted = post.reverse.filter (fun v => !changed.state.base.base.core.machine.visited v) ∧
        changed.charge ≤ 1024*PaperLexCore.suffixWork succ pred V pre x := by
  have hg : GlobalOrder.Model state.base.base.core.globalOrder order := hm.core.core.core.core.globalOrder
  by_cases hi : (probe ins (E x y) state.base.base.core.globalOrder.position x y).idle = true
  · simp only [dispatch,ite_eq_left hi]
    exact model_transport E _ r V order state hm hr hn (idle_ahead ins E x y _ order hg hi)
  · have hf : (probe ins (E x y) state.base.base.core.globalOrder.position x y).idle = false := by
      cases h : (probe ins (E x y) state.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (hi h)
    obtain ⟨pre,post,he,ha,hy⟩ := active_segment ins E x y _ order hg hf
    have hseg : PaperLexCore.Model E r V (pre ++ x :: post) state := by rw [← he]; exact hm
    have hcorrect := PaperLexCore.update_correct_charge ins E r x y V pre post state hseg succ pred
      hr hn hxy.2 hy ha hsucc hsn hpred hc
    simp only [dispatch,ite_eq_right hi]
    exact ⟨pre,post,he,hcorrect⟩

theorem dispatch_preserves (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hxy : x ∈ V ∧ y ∈ V)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v = true)
    (hc : Closed (Dynamic.update ins E x y) V) :
    ∃ selected, PaperLexCore.Model (Dynamic.update ins E x y) r V selected
      (stateAfter state (dispatch ins E r x y V order state hm succ pred)) := by
  have h := dispatch_correct ins E r x y V order state hm succ pred hr hn hxy hsucc hsn hpred hc
  cases hd : dispatch ins E r x y V order state hm succ pred with
  | none =>
    rw [hd] at h
    exact ⟨order,h.1⟩
  | some changed =>
    rw [hd] at h
    obtain ⟨pre,post,_,hmodel,_,_,_⟩ := h
    exact ⟨(pre ++ [x]) ++ changed.suffix,hmodel⟩

end DynamicLexBFS.PaperFrontend
