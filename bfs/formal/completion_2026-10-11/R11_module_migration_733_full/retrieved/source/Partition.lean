module
public import Order
public import History
public import Size

@[expose] public section


/-! An independently defined executable ordered partition. `classes` is a
most-significant-bit radix partition, not a predicate asserting maximality.
The proofs connect its front to chronological comparison and four points.
-/
namespace DynamicLexBFS.Partition
variable {α : Type}

def nonempty (C : List α) : List (List α) := if C = [] then [] else [C]

def classes (E : α → α → Bool) : List α → List α → List (List α)
  | [], C => nonempty C
  | p :: ps, C => classes E ps (C.filter (E p)) ++ classes E ps (C.filter (fun v => !E p v))

def splitCell (A : α → Bool) (C : List α) :=
  nonempty (C.filter A) ++ nonempty (C.filter (fun v => !A v))

def refine (A : α → Bool) (Q : List (List α)) := Q.flatMap (splitCell A)
def trim (keep : α → Bool) (Q : List (List α)) := Q.flatMap (fun C => nonempty (C.filter keep))

def Front (v : α) (Q : List (List α)) : Prop := ∃ C rest, Q = C :: rest ∧ v ∈ C

def better (E : α → α → Bool) : List α → α → α → Bool
  | [], _, _ => false
  | p :: ps, a, b => if E p a == E p b then better E ps a b else E p a

theorem front_nonempty (v : α) (C : List α) : Front v (nonempty C) ↔ v ∈ C := by
  by_cases hc : C = [] <;> simp [nonempty, hc, Front]

theorem front_append (v : α) (Q S : List (List α)) :
    Front v (Q ++ S) ↔ Front v Q ∨ (Q = [] ∧ Front v S) := by
  cases Q <;> simp [Front]

theorem nonempty_flatten (C : List α) : (nonempty C).flatten = C := by
  by_cases hc : C = [] <;> simp [nonempty, hc]

theorem classes_vertices (E : α → α → Bool) (ps C : List α) :
    (classes E ps C).flatten.Perm C := by
  induction ps generalizing C with
  | nil => simp only [classes, nonempty_flatten]; exact .refl _
  | cons p ps ih =>
    simp only [classes, List.flatten_append]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm (E p) C)

theorem classes_empty (E : α → α → Bool) (ps : List α) : classes E ps [] = [] := by
  induction ps with
  | nil => simp [classes, nonempty]
  | cons _ _ ih => simp [classes, ih]

theorem classes_nil_iff (E : α → α → Bool) (ps C : List α) : classes E ps C = [] ↔ C = [] := by
  constructor
  · intro h; have hp := (classes_vertices E ps C).symm
    simp only [h, List.flatten_nil] at hp
    exact hp.eq_nil
  · intro h; subst C; exact classes_empty E ps

/-- A front vertex is exactly a member with a lexicographically maximal label. -/
theorem front_classes_iff (E : α → α → Bool) (ps C : List α) (v : α) :
    Front v (classes E ps C) ↔ v ∈ C ∧ ∀ w ∈ C, better E ps w v = false := by
  induction ps generalizing C with
  | nil => simp [classes, front_nonempty, better]
  | cons p ps ih =>
    rw [classes, front_append, ih, ih, classes_nil_iff]
    constructor
    · intro h
      rcases h with ⟨hv, hmax⟩ | ⟨hempty, hv, hmax⟩
      · obtain ⟨hvc, hvp⟩ := List.mem_filter.mp hv
        refine ⟨hvc, ?_⟩
        intro w hw
        cases he : E p w with
        | false => simp [better, he, hvp]
        | true => simpa [better, he, hvp] using hmax w (List.mem_filter.mpr ⟨hw, he⟩)
      · obtain ⟨hvc, hvp⟩ := List.mem_filter.mp hv
        have hvf : E p v = false := by simpa using hvp
        refine ⟨hvc, ?_⟩
        intro w hw
        have hwf : E p w = false := by
          have hf := (List.filter_eq_nil_iff.mp hempty) w hw
          simpa using hf
        simpa [better, hwf, hvf] using hmax w (List.mem_filter.mpr ⟨hw, by simp [hwf]⟩)
    · rintro ⟨hv, hmax⟩
      cases he : E p v with
      | false =>
        right
        refine ⟨?_, List.mem_filter.mpr ⟨hv, by simp [he]⟩, ?_⟩
        · apply List.filter_eq_nil_iff.mpr
          intro w hw
          have h := hmax w hw
          cases hwp : E p w <;> simp_all [better]
        · intro w hw
          obtain ⟨hwc, hwp⟩ := List.mem_filter.mp hw
          have hwf : E p w = false := by simpa using hwp
          simpa [better, he, hwf] using hmax w hwc
      | true =>
        left
        refine ⟨List.mem_filter.mpr ⟨hv, he⟩, ?_⟩
        intro w hw
        obtain ⟨hwc, hwp⟩ := List.mem_filter.mp hw
        simpa [better, he, hwp] using hmax w hwc

theorem better_self (E : α → α → Bool) (ps : List α) (v : α) : better E ps v v = false := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [better, ih]

theorem classes_append (E : α → α → Bool) (pre post C : List α) :
    classes E (pre ++ post) C = (classes E pre C).flatMap (classes E post) := by
  induction pre generalizing C with
  | nil => by_cases hc : C = [] <;> simp [classes, nonempty, hc, classes_empty]
  | cons p ps ih => simp only [List.cons_append, classes, List.flatMap_append, ih]

/-- Appending one pivot is exactly ordinary in-place ordered refinement. -/
theorem classes_next (E : α → α → Bool) (ps C : List α) (p : α) :
    classes E (ps ++ [p]) C = refine (E p) (classes E ps C) := by
  rw [classes_append]
  rfl

theorem filter_commute (A B : α → Bool) (C : List α) :
    (C.filter A).filter B = (C.filter B).filter A := by
  simp only [List.filter_filter]
  apply List.filter_congr
  intro v _; exact Bool.and_comm _ _

theorem classes_filter (E : α → α → Bool) (ps C : List α) (keep : α → Bool) :
    classes E ps (C.filter keep) = trim keep (classes E ps C) := by
  induction ps generalizing C with
  | nil => by_cases hc : C = [] <;> simp [classes, nonempty, trim, hc]
  | cons p ps ih =>
    simp only [classes, trim, List.flatMap_append]
    rw [filter_commute keep (E p) C, filter_commute keep (fun v => !E p v) C]
    rw [ih, ih]
    rfl

theorem mem_unit_range (a start n : Nat) :
    a ∈ List.range' start n ↔ start ≤ a ∧ a < start+n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, he⟩; omega
  · intro h; exact ⟨a-start, by omega, by omega⟩

theorem better_range' (E : Nat → Nat → Bool) (n start a b : Nat) :
    better E (List.range' start n) a b =
      Order.better n (fun i => E (start+i) a) (fun i => E (start+i) b) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, better, Order.better, Nat.add_zero, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- Positions 0..n-1 are the reachable vertices in the proposed order. -/
def atTime (E : Nat → Nat → Bool) (n b : Nat) :=
  classes E (List.range b) (List.range' b (n-b))

def ReplayFront (E : Nat → Nat → Bool) (n : Nat) : Prop :=
  ∀ b, b < n → Front b (atTime E n b)

theorem front_replay_iff_labels (E : Nat → Nat → Bool) (n : Nat) :
    ReplayFront E n ↔ Order.LabelValid E n := by
  have hr : ∀ b a v, better E (List.range b) a v =
      Order.better b (fun c => E c a) (fun c => E c v) := by
    intro b a v
    simpa only [List.range_eq_range', Nat.zero_add] using better_range' E b 0 a v
  constructor
  · intro h b a hba han
    have hb := (front_classes_iff E _ _ b).mp (h b (by omega))
    have ham : a ∈ List.range' b (n-b) := by rw [mem_unit_range]; omega
    simpa only [hr] using hb.2 a ham
  · intro h b hbn
    apply (front_classes_iff E _ _ b).mpr
    refine ⟨?_, ?_⟩
    · rw [mem_unit_range]; omega
    · intro a ha
      rw [mem_unit_range] at ha
      by_cases he : a = b
      · subst a; exact better_self E _ b
      · rw [hr]; exact h b a (by omega) (by omega)

/-- The four-point theorem for the executable chronological partition front.
The stopping/reachability condition is handled separately in Reachability. -/
theorem front_replay_iff_four_point (E : Nat → Nat → Bool) (n : Nat) :
    ReplayFront E n ↔ Order.FourPoint E n :=
  (front_replay_iff_labels E n).trans (Order.label_valid_iff_four_point E n)

theorem embed_fringe (p : α) (t : Nat) (C : List α) (A : α → Bool) :
    History.fringe (History.embed p t (MemberLists.record C A)) = splitCell A C := by
  by_cases hh : C.filter A = []
  · have hm : C.filter (fun v => !A v) = C := by
      apply List.filter_eq_self.mpr
      intro v hv
      have he := (List.filter_eq_nil_iff.mp hh) v hv
      simpa using he
    simp only [MemberLists.record, History.embed, History.fringe,
      splitCell, hh, hm, nonempty, ite_true, List.nil_append]
  · simp only [MemberLists.record, ite_eq_right hh, History.embed, History.fringe, splitCell, nonempty]

theorem refine_fringe (p : α) (t : Nat) (A : α → Bool) (h : History.Tree α) :
    History.fringe (History.refine p t A h) = refine A (History.fringe h) := by
  induction h with
  | cell C =>
    rw [History.refine, embed_fringe]
    by_cases hc : C = [] <;> simp [refine, History.fringe, nonempty, splitCell, hc]
  | done _ _ => simp [History.refine, History.fringe, refine]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [History.refine, History.fringe, ihl, ihr, refine, List.flatMap_append]

theorem pop_cell_fringe [DecidableEq α] (v : α) (t : Nat) (C : List α) :
    History.fringe (History.pop v t (.cell C)) = nonempty (C.erase v) := by
  by_cases hv : v ∈ C
  · by_cases he : C.erase v = [] <;> simp [History.pop, hv, he, History.fringe, nonempty]
  · simp only [History.pop, ite_eq_right hv, History.fringe, List.erase_of_not_mem hv, nonempty]

theorem pop_fringe [DecidableEq α] (v : α) (t : Nat) (h : History.Tree α)
    (hn : (History.vertices h).Nodup) :
    History.fringe (History.pop v t h) = trim (fun w => w != v) (History.fringe h) := by
  induction h with
  | cell C =>
    change C.Nodup at hn
    rw [pop_cell_fringe, List.Nodup.erase_eq_filter hn]
    by_cases hc : C = [] <;> simp [trim, History.fringe, nonempty, hc]
  | done _ _ => simp [History.pop, History.fringe, trim]
  | branch _ _ _ _ _ ihl ihr =>
    have hs := List.nodup_append.mp hn
    simp only [History.pop, History.fringe, ihl hs.1, ihr hs.2.1, trim, List.flatMap_append]

theorem step_fringe [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat)
    (h : History.Tree α) (hn : (History.vertices h).Nodup) :
    History.fringe (History.step E v t h) =
      refine (E v) (trim (fun w => w != v) (History.fringe h)) := by
  rw [History.step, refine_fringe, pop_fringe v t h hn]

theorem remaining_next (n b : Nat) (hb : b < n) :
    (List.range' b (n-b)).filter (fun w => w != b) = List.range' (b+1) (n-(b+1)) := by
  have he : n-b = (n-(b+1))+1 := by omega
  rw [he, List.range'_succ]
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply List.filter_eq_self.mpr
  intro w hw
  rw [mem_unit_range] at hw
  have hn : w ≠ b := by omega
  simp [hn]

/-- These are the ordinary remove-selected-vertex/refine transitions, not
independently chosen partitions for each time. -/
theorem atTime_next (E : Nat → Nat → Bool) (n b : Nat) (hb : b < n) :
    atTime E n (b+1) = refine (E b) (trim (fun w => w != b) (atTime E n b)) := by
  unfold atTime
  rw [List.range_succ, classes_next, ← classes_filter, remaining_next n b hb]

end DynamicLexBFS.Partition
