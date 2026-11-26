module
public import CertificateIndex

@[expose] public section


/-! Certificate-specific cut semantics for the memoized parent walks.
Birth times are separate from split/pop times. Index construction is a
ghost representation of stored handles, not per-query work. The theorem
identifies every unpopped leaf's returned cell; list grouping is separate.
-/
namespace DynamicLexBFS.Fringe
open History Size CertificateIndex MemoWalk EventCharge
variable {α : Type}

def Chronological (born : Nat) : Tree α → Prop
  | .cell _ => True
  | .done _ t => born ≤ t
  | .branch _ t _ l r => born ≤ t ∧ Chronological t l ∧ Chronological t r

theorem refine_chronological (h : Tree α) (born t : Nat) (p : α) (A : α → Bool)
    (hc : Chronological born h) (hb : Bounded t h) (ht : born ≤ t) :
    Chronological born (refine p t A h) := by
  induction h generalizing born with
  | cell C =>
    simp only [refine, MemberLists.record]
    split <;> simp [embed,Chronological,ht]
  | done _ _ => exact hc
  | branch _ s _ _ _ ihl ihr =>
    exact ⟨hc.1,ihl s hc.2.1 hb.2.1 hb.1,ihr s hc.2.2 hb.2.2 hb.1⟩

theorem pop_chronological [DecidableEq α] (h : Tree α) (born t : Nat) (v : α)
    (hc : Chronological born h) (hb : Bounded t h) (ht : born ≤ t) :
    Chronological born (pop v t h) := by
  induction h generalizing born with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Chronological,ht]
  | done _ _ => exact hc
  | branch _ s _ _ _ ihl ihr =>
    exact ⟨hc.1,ihl s hc.2.1 hb.2.1 hb.1,ihr s hc.2.2 hb.2.2 hb.1⟩

theorem run_chronological [DecidableEq α] (E : α → α → Bool) (vs : List α)
    (h : Tree α) (born t : Nat) (hc : Chronological born h)
    (hb : Bounded t h) (ht : born ≤ t) : Chronological born (run E t vs h) := by
  induction vs generalizing h t with
  | nil => exact hc
  | cons v vs ih =>
    have hp := pop_chronological h born t v hc hb ht
    have hpb := pop_bounded t t (by omega) v h hb
    have hs := refine_chronological (pop v t h) born t v (E v) hp hpb ht
    exact ih (step E v t h) (t+1) hs
      (History.bounded_mono t (t+1) (by omega) _ (step_bounded t t (by omega) E v h hb)) (by omega)

theorem initial_chronological [DecidableEq α] (r : α) (V : List α) :
    Chronological 0 (initial r V) := by
  unfold initial; split <;> simp [Chronological]

theorem recorded_chronological [DecidableEq α] (E : α → α → Bool)
    (r : α) (V vs : List α) : Chronological 0 (run E 1 vs (initial r V)) :=
  run_chronological E vs (initial r V) 0 1 (initial_chronological r V)
    (History.bounded_mono 0 1 (by omega) _ (initial_bounded r V)) (by omega)

theorem chronological_equiv (h h' : Tree α) (he : Equiv h h') (born : Nat) :
    Chronological born h ↔ Chronological born h' := by
  induction he generalizing born with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [Chronological,ihl,ihr]

/-- Leaf handles for precisely the vertices not yet selected at T. -/
def liveLeaves (T : Nat) : Tree α → Nat → List (α × Nat)
  | .cell C, i => C.map (fun v => (v,i))
  | .done v s, i => if T < s then [(v,i)] else []
  | .branch _ _ _ l r, i => liveLeaves T l (i+1) ++ liveLeaves T r (i+1+nodes l)

/-- The cut's cells, flattened to (member, original handle) pairs.
This is a specification; evaluating it by a tree scan is not charged as
constant time. Empty cells contribute no members. -/
def cutLabels (T : Nat) : Tree α → Nat → List (α × Nat)
  | .cell C, i => C.map (fun v => (v,i))
  | .done v s, i => if T < s then [(v,i)] else []
  | .branch _ s _ l r, i => if T < s then
      (vertices l ++ vertices r).map (fun v => (v,i))
    else cutLabels T l (i+1) ++ cutLabels T r (i+1+nodes l)

def cutCells (T : Nat) : Tree α → Nat → List (Nat × List α)
  | .cell C, i => if C = [] then [] else [(i,C)]
  | .done v s, i => if T < s then [(i,[v])] else []
  | .branch _ s _ l r, i => if T < s then
      if vertices l ++ vertices r = [] then [] else [(i,vertices l ++ vertices r)]
    else cutCells T l (i+1) ++ cutCells T r (i+1+nodes l)

theorem cutCells_fringe (T : Nat) (h : Tree α) (i : Nat) :
    (cutCells T h i).map Prod.snd = fringe (cut T h) := by
  induction h generalizing i with
  | cell C => simp only [cutCells,cut,fringe]; split <;> rfl
  | done v s => simp only [cutCells,cut]; split <;> simp [fringe]
  | branch k s cache l r ihl ihr =>
    simp only [cutCells,cut]; split
    · simp only [fringe]; split <;> rfl
    · simp only [List.map_append,fringe,ihl,ihr]

theorem cutCells_labels (T : Nat) (h : Tree α) (i : Nat) :
    (cutCells T h i).flatMap (fun c => c.2.map (fun v => (v,c.1))) = cutLabels T h i := by
  induction h generalizing i with
  | cell C => simp only [cutCells,cutLabels]; split <;> simp_all
  | done v s => simp only [cutCells,cutLabels]; split <;> simp
  | branch k s cache l r ihl ihr =>
    simp only [cutCells,cutLabels]; split
    · split <;> simp_all
    · simp only [List.flatMap_append,ihl,ihr]

def Represents (F : Forest) (T : Nat) (h : Tree α) (i p born : Nat) : Prop :=
  ∀ v ∈ enumerate h i p born,
    F.parent v.id = v.parent ∧ F.later v.id = decide (T < v.born)

theorem represents_self (F : Forest) (T : Nat) (h : Tree α) (i p born : Nat)
    (hr : Represents F T h i p born) :
    F.parent i = p ∧ F.later i = decide (T < born) := by
  apply hr ⟨i,p,born,h⟩
  cases h <;> simp [enumerate]

theorem represents_children (F : Forest) (T : Nat) (k : Kind α) (s : Nat)
    (cache : List α) (l r : Tree α) (i p born : Nat)
    (hr : Represents F T (.branch k s cache l r) i p born) :
    Represents F T l (i+1) i s ∧ Represents F T r (i+1+nodes l) i s := by
  constructor
  · intro v hv; exact hr v (by simp [enumerate,hv])
  · intro v hv; exact hr v (by simp [enumerate,hv])

/-- If a subtree was born after the cut, every live leaf walks through
its root to the same earlier cell, and all its vertices are unpopped. -/
theorem post_cut_targets (F : Forest) (T : Nat) (h : Tree α) (i p born : Nat)
    (hr : Represents F T h i p born) (hc : Chronological born h) (ht : T < born) :
    (liveLeaves T h i).map (fun z => (z.1,target F z.2)) =
      (vertices h).map (fun v => (v,target F p)) := by
  induction h generalizing i p born with
  | cell C =>
    have hh := represents_self F T (.cell C) i p born hr
    have hi : target F i = target F p := by
      rw [target,hh.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hh.1]
    simp [liveLeaves,vertices,List.map_map,hi]
  | done v s =>
    have hh := represents_self F T (.done v s) i p born hr
    have hi : target F i = target F p := by
      rw [target,hh.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hh.1]
    have hs : T < s := by change born ≤ s at hc; omega
    simp [liveLeaves,vertices,hs,hi]
  | branch k s cache l r ihl ihr =>
    have hh := represents_self F T (.branch k s cache l r) i p born hr
    have hi : target F i = target F p := by
      rw [target,hh.2]; simp only [decide_eq_true ht,dite_eq_left]; rw [hh.1]
    have hrs := represents_children F T k s cache l r i p born hr
    have hs : T < s := by have hh := hc.1; omega
    simp only [liveLeaves,List.map_append,vertices]
    rw [ihl (i+1) i s hrs.1 hc.2.1 hs, ihr (i+1+nodes l) i s hrs.2 hc.2.2 hs]
    simp only [hi]

/-- The actual indexed certificate's parent targets coincide exactly
with the cells obtained by cutting its recorded history at T. -/
theorem cut_targets (F : Forest) (T : Nat) (h : Tree α) (i p born : Nat)
    (hr : Represents F T h i p born) (hc : Chronological born h) (ht : born ≤ T) :
    (liveLeaves T h i).map (fun z => (z.1,target F z.2)) = cutLabels T h i := by
  induction h generalizing i p born with
  | cell C =>
    have hh := represents_self F T (.cell C) i p born hr
    have hi : target F i = i := by rw [target,hh.2]; simp [Nat.not_lt.mpr ht]
    simp [liveLeaves,cutLabels,List.map_map,hi]
  | done v s =>
    have hh := represents_self F T (.done v s) i p born hr
    have hi : target F i = i := by rw [target,hh.2]; simp [Nat.not_lt.mpr ht]
    simp only [liveLeaves,cutLabels]; split <;> simp [hi]
  | branch k s cache l r ihl ihr =>
    have hh := represents_self F T (.branch k s cache l r) i p born hr
    have hi : target F i = i := by rw [target,hh.2]; simp [Nat.not_lt.mpr ht]
    have hrs := represents_children F T k s cache l r i p born hr
    simp only [liveLeaves,List.map_append,cutLabels]
    by_cases hs : T < s
    · rw [ite_eq_left hs,post_cut_targets F T l (i+1) i s hrs.1 hc.2.1 hs,
        post_cut_targets F T r (i+1+nodes l) i s hrs.2 hc.2.2 hs]
      simp only [hi]
    · rw [ite_eq_right hs,ihl (i+1) i s hrs.1 hc.2.1 (by omega),
        ihr (i+1+nodes l) i s hrs.2 hc.2.2 (by omega)]

theorem certificate_cut_targets (T : Nat) (h : Tree α) (hc : Chronological 0 h) :
    (liveLeaves T h 1).map (fun z => (z.1,target (forest h T) z.2)) = cutLabels T h 1 :=
  cut_targets (forest h T) T h 1 0 0 (forest_member h T) hc (Nat.zero_le T)

/-- The suffix/degree charge is now instantiated on the concrete
certificate, with no caller-supplied forest height or node cover. -/
theorem suffix_walk_cost [DecidableEq α] (T t : Nat) (E : α → α → Bool)
    (vs V U : List α) (h : Tree α) (starts : List Nat)
    (hb : Bounded T h) (hn : (vertices h).Nodup) (hp : (vertices h).Perm V)
    (hv : vs.Nodup) (hu : vs ⊆ U) (hs : starts.length ≤ U.length) :
    (batch (forest (run E t vs h) T) starts (fun _ => none)).visits ≤
      3 * U.length + 2 * weight (degree E V) U := by
  have hw := (certificate_walk_bound (run E t vs h) T starts).2
  have he := suffix_event_charge T t E vs V U h hb hn hp hv hu
  omega

end DynamicLexBFS.Fringe
