module
public import History

@[expose] public section


/-! Boundary surgery on actual finite list trees. `amend` reads the OLD
boundary event; it does not rebuild it from the new graph. Older nodes retain
their identities (structural paths), times, kinds and caches. The theorem
compares complete trees, with permutation allowed only within member lists.
-/
namespace DynamicLexBFS.Dynamic
open History
variable {α : Type} [DecidableEq α]

def changed (ins : Bool) (A : α → Bool) (y v : α) : Bool :=
  if v = y then ins else A v

def edit (ins : Bool) (y : α) (e : MemberLists.CellEvent α) :=
  if ins then MemberLists.insert y e else MemberLists.delete y e

/-- No pre-existing hit event at this boundary time. Pop events at t are allowed. -/
def Before (p : α) (t : Nat) : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch k s _ l r => ¬ (k = .hit p ∧ s = t) ∧ Before p t l ∧ Before p t r

def amend (ins : Bool) (p y : α) (t : Nat) : Tree α → Tree α
  | .cell C => if y ∈ C then embed p t (edit ins y (.unsplit C)) else .cell C
  | .done v s => .done v s
  | .branch k s cache l r =>
      if k = .hit p ∧ s = t then
        match l, r with
        | .cell H, .cell M => if y ∈ H ++ M then embed p t (edit ins y (.split H M))
            else .branch k s cache l r
        | _, _ => .branch k s cache l r
      else .branch k s cache (amend ins p y t l) (amend ins p y t r)

theorem edit_list_correct (ins : Bool) (C : List α) (A : α → Bool) (y : α)
    (hc : C.Nodup) (hy : y ∈ C) (ha : A y = !ins) :
    MemberLists.Equivalent (edit ins y (MemberLists.record C A))
      (MemberLists.record C (changed ins A y)) := by
  cases ins with
  | false =>
    have hp := (MemberLists.deletion_list_correct C A y hc hy ha).1
    have he : changed false A y = (fun v => A v && v != y) := by
      funext v; by_cases h : v = y <;> simp [changed, h]
    simpa only [edit, Bool.false_eq_true, ite_false, he] using hp
  | true =>
    have hp := (MemberLists.insertion_list_correct C A y hc hy ha).1
    have he : changed true A y = (fun v => A v || v == y) := by
      funext v; by_cases h : v = y <;> simp [changed, h]
    simpa only [edit, ite_true, he] using hp

theorem record_unchanged_off_head (ins : Bool) (C : List α) (A : α → Bool) (y : α)
    (hy : y ∉ C) : MemberLists.record C (changed ins A y) = MemberLists.record C A := by
  have hn : ∀ v ∈ C, v ≠ y := by intro v hv he; subst v; exact hy hv
  have hh : C.filter (changed ins A y) = C.filter A :=
    List.filter_congr (fun v hv => by simp only [changed, ite_eq_right (hn v hv)])
  have hm : C.filter (fun v => !changed ins A y v) = C.filter (fun v => !A v) :=
    List.filter_congr (fun v hv => by simp only [changed, ite_eq_right (hn v hv)])
  simp only [MemberLists.record, hh, hm]

theorem amend_embed (ins : Bool) (p y : α) (t : Nat) (e : MemberLists.CellEvent α) :
    amend ins p y t (embed p t e) =
      if y ∈ MemberLists.contents e then embed p t (edit ins y e) else embed p t e := by
  cases e <;> simp only [embed, amend, MemberLists.contents, and_self, ite_true] <;> rfl

/-- Complete history equality after correcting the old refinement. The
assumptions express only a fresh boundary and duplicate-free input members. -/
theorem amend_refine_correct (ins : Bool) (p y : α) (t : Nat) (A : α → Bool)
    (h : Tree α) (hb : Before p t h) (hn : (vertices h).Nodup) (ha : A y = !ins) :
    Equiv (amend ins p y t (refine p t A h)) (refine p t (changed ins A y) h) := by
  induction h with
  | cell C =>
    simp only [refine, amend_embed]
    have hp := MemberLists.record_contents C A
    by_cases hy : y ∈ C
    · rw [ite_eq_left (hp.mem_iff.mpr hy)]
      exact embed_equiv p t (edit_list_correct ins C A y hn hy ha)
    · rw [ite_eq_right (fun hm => hy (hp.mem_iff.mp hm)), record_unchanged_off_head ins C A y hy]
      exact Equiv.refl _
  | done v s => exact .done v s
  | branch k s cache l r ihl ihr =>
    simp only [refine, amend, ite_eq_right hb.1]
    have hs := List.nodup_append.mp hn
    exact .branch (ihl hb.2.1 hs.1) (ihr hb.2.2 hs.2.1)

omit [DecidableEq α] in
theorem bounded_before (p : α) (T t : Nat) (ht : T < t) (h : Tree α) (hb : Bounded T h) :
    Before p t h := by
  induction h with
  | cell _ => trivial
  | done _ _ => trivial
  | branch k s cache l r ihl ihr =>
    refine ⟨?_, ihl hb.2.1, ihr hb.2.2⟩
    intro he; have := hb.1; omega

theorem before_pop (p v : α) (t : Nat) (h : Tree α) (hb : Before p t h) :
    Before p t (pop v t h) := by
  induction h with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Before]
  | done _ _ => trivial
  | branch _ _ _ _ _ ihl ihr => exact ⟨hb.1, ihl hb.2.1, ihr hb.2.2⟩

def update (ins : Bool) (E : α → α → Bool) (x y : α) (u v : α) :=
  if u = x then changed ins (E x) y v else E u v

theorem unchanged_tail (ins : Bool) (E : α → α → Bool) (x y u : α) (hu : u ≠ x) :
    update ins E x y u = E u := by funext v; simp only [update, ite_eq_right hu]

theorem prefix_before_tail (ins : Bool) (E : α → α → Bool) (x y : α)
    (t : Nat) (pre : List α) (h : Tree α) (hx : x ∉ pre) :
    run E t pre h = run (update ins E x y) t pre h := by
  apply run_prefix_equal
  intro p hp
  exact (unchanged_tail ins E x y p (fun he => hx (he ▸ hp))).symm

theorem corrected_step (ins : Bool) (E : α → α → Bool) (x y : α)
    (T t : Nat) (ht : T < t) (h : Tree α) (hb : Bounded T h)
    (hn : (vertices h).Nodup) (ha : E x y = !ins) :
    Equiv (amend ins x y t (step E x t h)) (step (update ins E x y) x t h) := by
  have hp := amend_refine_correct ins x y t (E x) (pop x t h)
    (before_pop x x t h (bounded_before x T t ht h hb))
    ((pop_vertices x t h).symm.nodup hn) ha
  have hu : update ins E x y x = changed ins (E x) y := by
    funext v; simp only [update, ite_true]
  simpa only [step, hu] using hp

/-- Resume under arbitrary common tie choices. The conclusion compares all
events, not just the selected order or the cell containing the updated head. -/
theorem corrected_resume (ins : Bool) (E : α → α → Bool) (x y : α)
    (T t : Nat) (ht : T < t) (h : Tree α) (hb : Bounded T h)
    (hn : (vertices h).Nodup) (ha : E x y = !ins) (suffix : List α) :
    Equiv
      (run (update ins E x y) (t+1) suffix (amend ins x y t (step E x t h)))
      (run (update ins E x y) (t+1) suffix (step (update ins E x y) x t h)) :=
  run_equiv _ _ _ (corrected_step ins E x y T t ht h hb hn ha)

theorem edit_equiv (ins : Bool) (y : α) {e f : MemberLists.CellEvent α}
    (he : MemberLists.Equivalent e f) :
    MemberLists.Equivalent (edit ins y e) (edit ins y f) := by
  cases e <;> cases f
  · cases ins
    · exact he
    · exact ⟨.refl _, he.erase y⟩
  · exact False.elim he
  · exact False.elim he
  · rename_i H M H' M'
    cases ins
    · have hh := he.1.erase y
      by_cases hem : H.erase y = []
      · have hem' := (perm_nil_iff hh).mp hem
        simpa only [edit, Bool.false_eq_true, ite_false, MemberLists.delete, ite_eq_left hem, ite_eq_left hem', MemberLists.Equivalent] using he.1.append he.2
      · have hem' : H'.erase y ≠ [] := fun h => hem ((perm_nil_iff hh).mpr h)
        simpa only [edit, Bool.false_eq_true, ite_false, MemberLists.delete, ite_eq_right hem, ite_eq_right hem', MemberLists.Equivalent] using
          (show (H.erase y).Perm (H'.erase y) ∧ (y :: M).Perm (y :: M') from ⟨hh, he.2.cons y⟩)
    · exact ⟨he.1.cons y, he.2.erase y⟩

theorem amend_equiv (ins : Bool) (p y : α) (t : Nat) {h h' : Tree α}
    (he : Equiv h h') : Equiv (amend ins p y t h) (amend ins p y t h') := by
  induction he with
  | @cell C D hp =>
    by_cases hc : y ∈ C
    · have hd := hp.mem_iff.mp hc
      simp only [amend, ite_eq_left hc, ite_eq_left hd]
      exact embed_equiv p t (edit_equiv ins y (e := .unsplit C) (f := .unsplit D) hp)
    · have hd : y ∉ D := fun h => hc (hp.mem_iff.mpr h)
      simp only [amend, ite_eq_right hc, ite_eq_right hd]
      exact .cell hp
  | done v s => exact .done v s
  | @branch k s cache l l' r r' hl hr ihl ihr =>
    by_cases hb : k = .hit p ∧ s = t
    · simp only [amend, ite_eq_left hb]
      have hh := Equiv.branch (k := k) (s := s) (cache := cache) hl hr
      cases hl <;> cases hr <;> try exact hh
      rename_i H H' hp M M' hq
      have hv := (hp.append hq).mem_iff (a := y)
      by_cases hy : y ∈ H ++ M
      · simp only [ite_eq_left hy, ite_eq_left (hv.mp hy)]
        exact embed_equiv p t (edit_equiv ins y (e := .split H M) (f := .split H' M') ⟨hp, hq⟩)
      · have hy' : y ∉ H' ++ M' := fun h => hy (hv.mpr h)
        simp only [ite_eq_right hy, ite_eq_right hy']
        exact hh
    · simp only [amend, ite_eq_right hb]
      exact .branch ihl ihr

/-- The full cut/correct/resume transformation of the functional history.
No equality to a freshly rebuilt boundary is assumed. It is derived above
from the old tree, list surgery, arc change, and chronological cut.
Validity of the chosen suffix and auxiliary BFS maps are separate claims. -/
theorem dynamic_history_correct (ins : Bool) (E : α → α → Bool) (x y : α)
    (T t : Nat) (ht : T < t) (base : Tree α) (hb : Bounded T base)
    (hn : (vertices base).Nodup) (ha : E x y = !ins)
    (oldSuffix newSuffix : List α) :
    Equiv
      (run (update ins E x y) (t+1) newSuffix
        (amend ins x y t (cut t (run E (t+1) oldSuffix (step E x t base)))))
      (run (update ins E x y) (t+1) newSuffix (step (update ins E x y) x t base)) := by
  have hbounded := step_bounded t t (Nat.le_refl t) E x base
    (bounded_mono T t (by omega) base hb)
  have hcut := recover_prefix t E oldSuffix (step E x t base) hbounded
  exact run_equiv _ _ _ ((amend_equiv ins x y t hcut).trans
    (corrected_step ins E x y T t ht base hb hn ha))

end DynamicLexBFS.Dynamic
