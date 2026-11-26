module
public import MemberLists

@[expose] public section


/-! A functional event tree with explicit internal member caches. The cache
is intentionally representable even when stale; Clean proves it is empty.
Popped leaves carry timestamps, allowing a completed execution to be cut
back to a prefix. Leaf member order is free, but multiplicity is preserved.
This model scans the tree; it is a specification, not the efficient Python
implementation or a proof of its pointer manipulation/costs.
-/
namespace DynamicLexBFS.History
variable {α : Type}

inductive Kind (α : Type) where
  | root
  | hit (pivot : α)
  | pop (pivot : α)
  deriving DecidableEq, Repr

inductive Tree (α : Type) where
  | cell (members : List α)
  | done (vertex : α) (time : Nat)
  | branch (kind : Kind α) (time : Nat) (cached : List α) (left right : Tree α)
  deriving DecidableEq, Repr

def vertices : Tree α → List α
  | .cell C => C
  | .done v _ => [v]
  | .branch _ _ _ l r => vertices l ++ vertices r

def Clean : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ _ cached l r => cached = [] ∧ Clean l ∧ Clean r

def Sound (h : Tree α) : Prop := Clean h ∧ (vertices h).Nodup

/-- Empty miss cells stay in the tree but not in the live partition. -/
def fringe : Tree α → List (List α)
  | .cell C => if C = [] then [] else [C]
  | .done _ _ => []
  | .branch _ _ _ l r => fringe l ++ fringe r

def embed (p : α) (t : Nat) : MemberLists.CellEvent α → Tree α
  | .unsplit C => .cell C
  | .split H M => .branch (.hit p) t [] (.cell H) (.cell M)

def refine (p : α) (t : Nat) (A : α → Bool) : Tree α → Tree α
  | .cell C => embed p t (MemberLists.record C A)
  | .done v s => .done v s
  | .branch k s cached l r => .branch k s cached (refine p t A l) (refine p t A r)

def pop [DecidableEq α] (v : α) (t : Nat) : Tree α → Tree α
  | .cell C => if v ∈ C then
      if C.erase v = [] then .done v t
      else .branch (.pop v) t [] (.done v t) (.cell (C.erase v))
    else .cell C
  | .done w s => .done w s
  | .branch k s cached l r => .branch k s cached (pop v t l) (pop v t r)

def step [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat) (h : Tree α) :=
  refine v t (E v) (pop v t h)

/-- A prescribed sequence of tie choices; validity is a separate front rule. -/
def run [DecidableEq α] (E : α → α → Bool) : Nat → List α → Tree α → Tree α
  | _, [], h => h
  | t, v :: vs, h => run E (t+1) vs (step E v t h)

def cut (T : Nat) : Tree α → Tree α
  | .cell C => .cell C
  | .done v s => if T < s then .cell [v] else .done v s
  | .branch k s cached l r => if T < s then .cell (vertices l ++ vertices r)
      else .branch k s cached (cut T l) (cut T r)

def Bounded (T : Nat) : Tree α → Prop
  | .cell _ => True
  | .done _ s => s ≤ T
  | .branch _ s _ l r => s ≤ T ∧ Bounded T l ∧ Bounded T r

/-- Same event identities/shape/times and cache, with leaf-list permutations. -/
inductive Equiv : Tree α → Tree α → Prop where
  | cell {C D} : C.Perm D → Equiv (.cell C) (.cell D)
  | done (v : α) (s : Nat) : Equiv (.done v s) (.done v s)
  | branch {k s cache l l' r r'} : Equiv l l' → Equiv r r' →
      Equiv (.branch k s cache l r) (.branch k s cache l' r')

theorem Equiv.refl (h : Tree α) : Equiv h h := by
  induction h with
  | cell C => exact .cell (.refl C)
  | done v s => exact .done v s
  | branch k s cache l r ihl ihr => exact .branch ihl ihr

theorem Equiv.symm {h h' : Tree α} (he : Equiv h h') : Equiv h' h := by
  induction he with
  | cell hp => exact .cell hp.symm
  | done v s => exact .done v s
  | branch _ _ ihl ihr => exact .branch ihl ihr

theorem Equiv.trans {a b c : Tree α} (h : Equiv a b) (h' : Equiv b c) : Equiv a c := by
  induction h generalizing c with
  | cell hp => cases h' with | cell hq => exact .cell (hp.trans hq)
  | done v s => exact h'
  | branch _ _ ihl ihr => cases h' with | branch hl hr => exact .branch (ihl hl) (ihr hr)

theorem Equiv.vertices {h h' : Tree α} (he : Equiv h h') : (vertices h).Perm (vertices h') := by
  induction he with
  | cell hp => exact hp
  | done v s => exact .refl _
  | branch _ _ ihl ihr => exact ihl.append ihr

theorem Equiv.clean {h h' : Tree α} (he : Equiv h h') : Clean h ↔ Clean h' := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [Clean, ihl, ihr]

theorem embed_vertices (p : α) (t : Nat) (e : MemberLists.CellEvent α) :
    vertices (embed p t e) = MemberLists.contents e := by cases e <;> rfl

theorem embed_clean (p : α) (t : Nat) (e : MemberLists.CellEvent α) : Clean (embed p t e) := by
  cases e <;> simp [embed, Clean]

theorem refine_vertices (p : α) (t : Nat) (A : α → Bool) (h : Tree α) :
    (vertices (refine p t A h)).Perm (vertices h) := by
  induction h with
  | cell C => exact (embed_vertices p t _ ▸ MemberLists.record_contents C A)
  | done _ _ => exact .refl _
  | branch _ _ _ _ _ ihl ihr => exact ihl.append ihr

theorem refine_clean (p : α) (t : Nat) (A : α → Bool) (h : Tree α) (hc : Clean h) :
    Clean (refine p t A h) := by
  induction h with
  | cell C => exact embed_clean p t _
  | done _ _ => trivial
  | branch _ _ _ _ _ ihl ihr => exact ⟨hc.1, ihl hc.2.1, ihr hc.2.2⟩

theorem pop_vertices [DecidableEq α] (v : α) (t : Nat) (h : Tree α) :
    (vertices (pop v t h)).Perm (vertices h) := by
  induction h with
  | cell C =>
    simp only [pop]
    split
    · rename_i hv
      have hp := (List.perm_cons_erase hv).symm
      split
      · rename_i he; simpa [vertices, he] using hp
      · exact hp
    · exact .refl _
  | done _ _ => exact .refl _
  | branch _ _ _ _ _ ihl ihr => exact ihl.append ihr

theorem pop_clean [DecidableEq α] (v : α) (t : Nat) (h : Tree α) (hc : Clean h) :
    Clean (pop v t h) := by
  induction h with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Clean]
  | done _ _ => trivial
  | branch _ _ _ _ _ ihl ihr => exact ⟨hc.1, ihl hc.2.1, ihr hc.2.2⟩

theorem step_vertices [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat) (h : Tree α) :
    (vertices (step E v t h)).Perm (vertices h) :=
  (refine_vertices v t (E v) _).trans (pop_vertices v t h)

theorem step_sound [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat) (h : Tree α)
    (hs : Sound h) : Sound (step E v t h) :=
  ⟨refine_clean v t (E v) _ (pop_clean v t h hs.1), (step_vertices E v t h).symm.nodup hs.2⟩

theorem run_vertices [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α) (h : Tree α) :
    (vertices (run E t vs h)).Perm (vertices h) := by
  induction vs generalizing t h with
  | nil => exact .refl _
  | cons v vs ih => exact (ih (t+1) (step E v t h)).trans (step_vertices E v t h)

theorem run_sound [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α) (h : Tree α)
    (hs : Sound h) : Sound (run E t vs h) := by
  induction vs generalizing t h with
  | nil => exact hs
  | cons v vs ih => exact ih (t+1) (step E v t h) (step_sound E v t h hs)

theorem cut_bounded (T : Nat) (h : Tree α) (hb : Bounded T h) : cut T h = h := by
  induction h with
  | cell _ => rfl
  | done _ _ => simp only [cut, Nat.not_lt.mpr hb, ite_false]
  | branch _ _ _ _ _ ihl ihr => simp only [cut, Nat.not_lt.mpr hb.1, ite_false, ihl hb.2.1, ihr hb.2.2]

theorem run_append [DecidableEq α] (E : α → α → Bool) (t : Nat) (pre post : List α) (h : Tree α) :
    run E t (pre ++ post) h = run E (t + pre.length) post (run E t pre h) := by
  induction pre generalizing t h with
  | nil => simp [run]
  | cons v vs ih => simpa [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t+1) (step E v t h)

theorem run_prefix_equal [DecidableEq α] (E E' : α → α → Bool)
    (t : Nat) (pre : List α) (h : Tree α)
    (same : ∀ p ∈ pre, E p = E' p) : run E t pre h = run E' t pre h := by
  induction pre generalizing t h with
  | nil => rfl
  | cons p ps ih =>
    have hp : E p = E' p := same p (by simp)
    have hs : step E p t h = step E' p t h := by simp only [step, hp]
    simp only [run, hs]
    exact ih (t+1) _ (fun q hq => same q (by simp [hq]))

theorem perm_nil_iff {C D : List α} (hp : C.Perm D) : C = [] ↔ D = [] := by
  simp only [List.eq_nil_iff_length_eq_zero, hp.length_eq]

theorem embed_equiv (p : α) (t : Nat) {e f : MemberLists.CellEvent α}
    (he : MemberLists.Equivalent e f) : Equiv (embed p t e) (embed p t f) := by
  cases e <;> cases f
  · exact .cell he
  · exact False.elim he
  · exact False.elim he
  · exact .branch (.cell he.1) (.cell he.2)

theorem refine_equiv (p : α) (t : Nat) (A : α → Bool) {h h' : Tree α}
    (he : Equiv h h') : Equiv (refine p t A h) (refine p t A h') := by
  induction he with
  | @cell C D hp =>
    have hh := hp.filter A
    have hm := hp.filter (fun v => !A v)
    by_cases hc : C.filter A = []
    · have hd := (perm_nil_iff hh).mp hc
      simpa only [refine, MemberLists.record, hc, hd, ite_eq_left, embed] using Equiv.cell hp
    · have hd : D.filter A ≠ [] := fun h => hc ((perm_nil_iff hh).mpr h)
      simpa only [refine, MemberLists.record, ite_eq_right hc, ite_eq_right hd, embed] using
        Equiv.branch (k := Kind.hit p) (s := t) (cache := []) (.cell hh) (.cell hm)
  | done v s => exact .done v s
  | branch _ _ ihl ihr => exact .branch ihl ihr

theorem pop_equiv [DecidableEq α] (v : α) (t : Nat) {h h' : Tree α}
    (he : Equiv h h') : Equiv (pop v t h) (pop v t h') := by
  induction he with
  | @cell C D hp =>
    have her := hp.erase v
    by_cases hc : v ∈ C
    · have hd := hp.mem_iff.mp hc
      by_cases hr : C.erase v = []
      · have hr' := (perm_nil_iff her).mp hr
        simpa only [pop, ite_eq_left hc, ite_eq_left hd, ite_eq_left hr, ite_eq_left hr'] using Equiv.done v t
      · have hr' : D.erase v ≠ [] := fun h => hr ((perm_nil_iff her).mpr h)
        simpa only [pop, ite_eq_left hc, ite_eq_left hd, ite_eq_right hr, ite_eq_right hr'] using
          Equiv.branch (k := Kind.pop v) (s := t) (cache := []) (.done v t) (.cell her)
    · have hd : v ∉ D := fun h => hc (hp.mem_iff.mpr h)
      simpa only [pop, ite_eq_right hc, ite_eq_right hd] using Equiv.cell hp
  | done v s => exact .done v s
  | branch _ _ ihl ihr => exact .branch ihl ihr

theorem run_equiv [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α)
    {h h' : Tree α} (he : Equiv h h') : Equiv (run E t vs h) (run E t vs h') := by
  induction vs generalizing t h h' with
  | nil => exact he
  | cons v vs ih => exact ih (t+1) (refine_equiv v t (E v) (pop_equiv v t he))

theorem cut_equiv (T : Nat) {h h' : Tree α} (he : Equiv h h') :
    Equiv (cut T h) (cut T h') := by
  induction he with
  | cell hp => exact .cell hp
  | done v s => exact Equiv.refl _
  | @branch k s cache l l' r r' hl hr ihl ihr =>
    simp only [cut]
    split
    · exact .cell (hl.vertices.append hr.vertices)
    · exact .branch ihl ihr

theorem cut_refine (T t : Nat) (later : T < t) (p : α) (A : α → Bool) (h : Tree α) :
    Equiv (cut T (refine p t A h)) (cut T h) := by
  induction h with
  | cell C =>
    by_cases hh : C.filter A = []
    · simp only [refine, MemberLists.record, ite_eq_left hh, embed, cut]
      exact .cell (.refl _)
    · simp only [refine, MemberLists.record, ite_eq_right hh, embed, cut, ite_eq_left later, vertices]
      exact .cell (List.filter_append_perm A C)
  | done v s => exact Equiv.refl _
  | branch k s cache l r ihl ihr =>
    simp only [refine, cut]
    split
    · exact .cell ((refine_vertices p t A l).append (refine_vertices p t A r))
    · exact .branch ihl ihr

theorem cut_pop [DecidableEq α] (T t : Nat) (later : T < t) (v : α) (h : Tree α) :
    Equiv (cut T (pop v t h)) (cut T h) := by
  induction h with
  | cell C =>
    simp only [pop]
    split
    · rename_i hv
      have hp := (List.perm_cons_erase hv).symm
      split
      · rename_i hr
        simp only [cut, ite_eq_left later]
        exact .cell (by simpa only [hr] using hp)
      · simp only [cut, ite_eq_left later, vertices, List.singleton_append]
        exact .cell hp
    · exact .cell (.refl _)
  | done _ _ => exact Equiv.refl _
  | branch k s cache l r ihl ihr =>
    simp only [pop, cut]
    split
    · exact .cell ((pop_vertices v t l).append (pop_vertices v t r))
    · exact .branch ihl ihr

theorem cut_step [DecidableEq α] (T t : Nat) (later : T < t)
    (E : α → α → Bool) (v : α) (h : Tree α) :
    Equiv (cut T (step E v t h)) (cut T h) :=
  (cut_refine T t later v (E v) _).trans (cut_pop T t later v h)

/-- Reversing all later subdivisions recovers the prefix tree, including
empty misses and equal-set ancestors. This is not a set-only projection. -/
theorem cut_run [DecidableEq α] (T t : Nat) (later : T < t)
    (E : α → α → Bool) (vs : List α) (h : Tree α) :
    Equiv (cut T (run E t vs h)) (cut T h) := by
  induction vs generalizing t h with
  | nil => exact Equiv.refl _
  | cons v vs ih => exact (ih (t+1) (by omega) _).trans (cut_step T t later E v h)

theorem recover_prefix [DecidableEq α] (T : Nat) (E : α → α → Bool)
    (suffix : List α) (base : Tree α) (hb : Bounded T base) :
    Equiv (cut T (run E (T+1) suffix base)) base := by
  simpa only [cut_bounded T base hb] using cut_run T (T+1) (by omega) E suffix base

theorem bounded_mono (S T : Nat) (hst : S ≤ T) (h : Tree α) (hb : Bounded S h) : Bounded T h := by
  induction h with
  | cell _ => trivial
  | done _ _ => exact Nat.le_trans hb hst
  | branch _ _ _ _ _ ihl ihr => exact ⟨Nat.le_trans hb.1 hst, ihl hb.2.1, ihr hb.2.2⟩

theorem refine_bounded (T t : Nat) (ht : t ≤ T) (p : α) (A : α → Bool)
    (h : Tree α) (hb : Bounded T h) : Bounded T (refine p t A h) := by
  induction h with
  | cell C =>
    simp only [refine, MemberLists.record]
    split <;> simp [embed, Bounded, ht]
  | done _ _ => exact hb
  | branch _ _ _ _ _ ihl ihr => exact ⟨hb.1, ihl hb.2.1, ihr hb.2.2⟩

theorem pop_bounded [DecidableEq α] (T t : Nat) (ht : t ≤ T) (v : α)
    (h : Tree α) (hb : Bounded T h) : Bounded T (pop v t h) := by
  induction h with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Bounded, ht]
  | done _ _ => exact hb
  | branch _ _ _ _ _ ihl ihr => exact ⟨hb.1, ihl hb.2.1, ihr hb.2.2⟩

theorem step_bounded [DecidableEq α] (T t : Nat) (ht : t ≤ T)
    (E : α → α → Bool) (v : α) (h : Tree α) (hb : Bounded T h) :
    Bounded T (step E v t h) :=
  refine_bounded T t ht v (E v) _ (pop_bounded T t ht v h hb)

end DynamicLexBFS.History
