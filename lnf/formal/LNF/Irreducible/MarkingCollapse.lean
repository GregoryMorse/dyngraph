module

/-! Irreducible paper, Definition "Marking collapse construction" (`def:collapse`).

Vertices are natural numbers.  A `Flow` carries the graph and a DFS jungle's preorder/postorder
timestamps; `anc a b` reads subtree membership `b ∈ T(a)` from them.  The construction is stated
twice: as the inductive least-closure specification (`Fact`) and as an executable stage with
a fuel-bounded closure.  `stage_sound`/`stage_least` link the two, and a decidable closure
check upgrades the executable result to the exact least set. -/


@[expose] public section
set_option autoImplicit false

namespace LNF.Irreducible

inductive LoopType | nonheader | self | reducible | irreducible
  deriving DecidableEq, Repr

structure Flow where
  verts : List Nat
  edge : Nat → Nat → Bool
  pre : Nat → Nat
  post : Nat → Nat
  parent : Nat → Option Nat

/-- `b ∈ T(a)`: subtree membership from the interval timestamps. -/
def Flow.anc (G : Flow) (a b : Nat) : Bool :=
  decide (G.pre a ≤ G.pre b ∧ G.post b ≤ G.post a)

def Flow.back (G : Flow) (w u : Nat) : Bool := G.edge w u && w != u && G.anc u w

/-- A non-back, non-self edge. -/
def Flow.plain (G : Flow) (w u : Nat) : Bool := G.edge w u && w != u && !G.anc u w

/-- A DFS jungle of the flow graph: tree edges are graph edges with ancestry, and no edge is
forward-cross (its source finishes before its target is entered). -/
def Flow.ValidDfs (G : Flow) : Prop :=
  (∀ v ∈ G.verts, ∀ p, G.parent v = some p → G.edge p v = true ∧ G.anc p v = true ∧ p ≠ v) ∧
  (∀ u ∈ G.verts, ∀ v ∈ G.verts, G.edge u v = true → ¬ G.post u < G.pre v) ∧
  (∀ v ∈ G.verts, G.pre v < G.post v)

/-- Partition state: representatives, immediate headers, loop types, recorded re-entries
`(w,u) ∈ ent h` meaning `w ∈ 𝓔_h(u)`. -/
structure CState where
  rho : Nat → Nat
  hdr : Nat → Option Nat
  typ : Nat → LoopType
  ent : Nat → List (Nat × Nat)

def CState.init : CState := ⟨fun v => v, fun _ => none, fun _ => .nonheader, fun _ => []⟩

inductive Item | b (g : Nat) | r (w u : Nat)
  deriving DecidableEq

/-- Seeds `S_h`: representatives of back-edge sources into `h`. -/
def seeds (G : Flow) (st : CState) (h : Nat) : List Nat :=
  (G.verts.filter (fun v => G.back v h)).map st.rho

/-- Least-closure specification of Definition `def:collapse`. -/
inductive Fact (G : Flow) (st : CState) (h : Nat) : Item → Prop
  | seed {g : Nat} : g ∈ seeds G st h → Fact G st h (.b g)
  | absorb {u w : Nat} : Fact G st h (.b u) → w ∈ G.verts → G.plain w u = true →
      G.anc h (st.rho w) = true → st.rho w ≠ h → Fact G st h (.b (st.rho w))
  | record {u w : Nat} : Fact G st h (.b u) → w ∈ G.verts → G.plain w u = true →
      G.anc h (st.rho w) = false → Fact G st h (.r w u)
  | inherit {g w u : Nat} : Fact G st h (.b g) → (w, u) ∈ st.ent g →
      G.anc h w = false → Fact G st h (.r w u)
  | reabsorb {g w u : Nat} : Fact G st h (.b g) → (w, u) ∈ st.ent g →
      G.anc h w = true → st.rho w ≠ h → Fact G st h (.b (st.rho w))

/-- One round of consequences of the items found so far. -/
def derived (G : Flow) (st : CState) (h : Nat) (items : List Item) : List Item :=
  items.flatMap fun it =>
    match it with
    | .b u =>
      ((G.verts.filter (fun w => G.plain w u)).flatMap fun w =>
        if G.anc h (st.rho w) && st.rho w != h then [Item.b (st.rho w)]
        else if !G.anc h (st.rho w) then [Item.r w u] else []) ++
      ((st.ent u).flatMap fun p =>
        if !G.anc h p.1 then [Item.r p.1 p.2]
        else if st.rho p.1 != h then [Item.b (st.rho p.1)] else [])
    | .r _ _ => []

def closureIter (G : Flow) (st : CState) (h : Nat) : Nat → List Item
  | 0 => ((seeds G st h).map Item.b).eraseDups
  | k + 1 => (closureIter G st h k ++ derived G st h (closureIter G st h k)).eraseDups

def Closed (G : Flow) (st : CState) (h : Nat) (L : List Item) : Prop :=
  (seeds G st h).map Item.b ⊆ L ∧ ∀ x ∈ derived G st h L, x ∈ L

theorem derived_sound (G : Flow) (st : CState) (h : Nat) (items : List Item)
    (sound : ∀ x ∈ items, Fact G st h x) : ∀ x ∈ derived G st h items, Fact G st h x := by
  intro x hx
  unfold derived at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨it, hit, hx⟩ := hx
  cases it with
  | r w u => simp at hx
  | b u =>
    have base := sound _ hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at hx
    rcases hx with ⟨w, hw, hx⟩ | ⟨p, hp, hx⟩
    · have plain := hw.2
      by_cases c1 : (G.anc h (st.rho w) && st.rho w != h) = true
      · simp [c1] at hx
        subst hx
        simp at c1
        exact Fact.absorb base hw.1 plain c1.1 c1.2
      · by_cases c2 : (!G.anc h (st.rho w)) = true
        · simp [c1, c2] at hx
          subst hx
          simp at c2
          exact Fact.record base hw.1 plain c2
        · simp [c1, c2] at hx
    · by_cases c1 : (!G.anc h p.1) = true
      · simp [c1] at hx
        subst hx
        simp at c1
        exact Fact.inherit base hp c1
      · by_cases c2 : (st.rho p.1 != h) = true
        · simp [c1, c2] at hx
          subst hx
          simp at c1 c2
          exact Fact.reabsorb base hp c1 c2
        · simp [c1, c2] at hx

theorem closureIter_sound (G : Flow) (st : CState) (h : Nat) (k : Nat) :
    ∀ x ∈ closureIter G st h k, Fact G st h x := by
  induction k with
  | zero =>
    intro x hx
    simp only [closureIter, List.mem_eraseDups, List.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact Fact.seed hg
  | succ k ih =>
    intro x hx
    simp only [closureIter, List.mem_eraseDups, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact derived_sound G st h _ ih x hx

/-- Any closed superset of the seeds contains every forced item. -/
theorem fact_least {G : Flow} {st : CState} {h : Nat} {L : List Item}
    (closed : Closed G st h L) {x : Item} (fact : Fact G st h x) : x ∈ L := by
  have member : ∀ {y : Item}, y ∈ derived G st h L → y ∈ L := fun hy => closed.2 _ hy
  induction fact with
  | seed hg => exact closed.1 (List.mem_map.mpr ⟨_, hg, rfl⟩)
  | @absorb u w base hw plain anc ne ih =>
    apply member
    unfold derived
    rw [List.mem_flatMap]
    refine ⟨.b u, ih, ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    left
    exact ⟨w, ⟨hw, plain⟩, by simp [anc, ne]⟩
  | @record u w base hw plain anc ih =>
    apply member
    unfold derived
    rw [List.mem_flatMap]
    refine ⟨.b u, ih, ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    left
    refine ⟨w, ⟨hw, plain⟩, ?_⟩
    by_cases c1 : (G.anc h (st.rho w) && st.rho w != h) = true
    · simp at c1; simp [anc] at c1
    · simp [anc]
  | @inherit g w u base mem anc ih =>
    apply member
    unfold derived
    rw [List.mem_flatMap]
    refine ⟨.b g, ih, ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    right
    exact ⟨(w, u), mem, by simp [anc]⟩
  | @reabsorb g w u base mem anc ne ih =>
    apply member
    unfold derived
    rw [List.mem_flatMap]
    refine ⟨.b g, ih, ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    right
    exact ⟨(w, u), mem, by simp [anc, ne]⟩

theorem closureIter_seeds (G : Flow) (st : CState) (h k : Nat) :
    (seeds G st h).map Item.b ⊆ closureIter G st h k := by
  induction k with
  | zero => exact fun _ hx => List.mem_eraseDups.mpr hx
  | succ k ih => exact fun x hx => List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl (ih hx)))

/-- Once an iterate is closed under one more round, it is exactly the least closed set:
every item is forced, and every forced item is present. -/
theorem closureIter_exact (G : Flow) (st : CState) (h k : Nat)
    (stable : ∀ x ∈ derived G st h (closureIter G st h k), x ∈ closureIter G st h k) :
    ∀ x, x ∈ closureIter G st h k ↔ Fact G st h x :=
  fun x => ⟨closureIter_sound G st h k x,
    fun f => fact_least ⟨closureIter_seeds G st h k, stable⟩ f⟩

/-- A round that adds nothing new makes the iterate stable, hence exact. -/
theorem closureIter_exact_of_step (G : Flow) (st : CState) (h k : Nat)
    (nothing : ∀ x ∈ closureIter G st h (k + 1), x ∈ closureIter G st h k) :
    ∀ x, x ∈ closureIter G st h k ↔ Fact G st h x :=
  closureIter_exact G st h k fun x hx =>
    nothing x (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hx)))

/-- Every forced item presupposes a seed: the closure is empty when `S_h` is empty. -/
theorem fact_seeds_ne {G : Flow} {st : CState} {h : Nat} {x : Item}
    (fact : Fact G st h x) : seeds G st h ≠ [] := by
  induction fact with
  | seed hg => intro e; rw [e] at hg; cases hg
  | absorb _ _ _ _ _ ih => exact ih
  | record _ _ _ _ ih => exact ih
  | inherit _ _ _ ih => exact ih
  | reabsorb _ _ _ _ ih => exact ih

/-- The body is non-empty exactly when `S_h` is non-empty. -/
theorem closureIter_body_ne_iff (G : Flow) (st : CState) (h k : Nat) :
    (closureIter G st h k).any (fun it => match it with | .b _ => true | .r _ _ => false) = true ↔
      seeds G st h ≠ [] := by
  constructor
  · intro a
    obtain ⟨it, hit, hb⟩ := List.any_eq_true.mp a
    exact fact_seeds_ne (closureIter_sound G st h k it hit)
  · intro ne
    cases hs : seeds G st h with
    | nil => exact absurd hs ne
    | cons g gs =>
      apply List.any_eq_true.mpr
      refine ⟨.b g, closureIter_seeds G st h k (List.mem_map.mpr ⟨g, by simp [hs], rfl⟩), rfl⟩

/-- Finite universe of items over the vertex set. -/
def uni (G : Flow) : List Item :=
  G.verts.map Item.b ++ G.verts.flatMap fun w => G.verts.map (Item.r w)

theorem mem_uni_b {G : Flow} {g : Nat} : Item.b g ∈ uni G ↔ g ∈ G.verts := by
  simp [uni]

theorem mem_uni_r {G : Flow} {w u : Nat} : Item.r w u ∈ uni G ↔ w ∈ G.verts ∧ u ∈ G.verts := by
  simp [uni]

/-- The state only mentions vertices of the flow. -/
structure Wf (G : Flow) (st : CState) : Prop where
  rho : ∀ v ∈ G.verts, st.rho v ∈ G.verts
  ent : ∀ g w u, (w, u) ∈ st.ent g → w ∈ G.verts ∧ u ∈ G.verts

theorem derived_mono (G : Flow) (st : CState) (h : Nat) {A B : List Item} (sub : ∀ x ∈ A, x ∈ B) :
    ∀ y ∈ derived G st h A, y ∈ derived G st h B := by
  intro y hy
  unfold derived at hy ⊢
  rw [List.mem_flatMap] at hy ⊢
  obtain ⟨it, hit, hy⟩ := hy
  exact ⟨it, sub _ hit, hy⟩

theorem derived_uni {G : Flow} {st : CState} {h : Nat} (wf : Wf G st) {A : List Item}
    (hA : ∀ x ∈ A, x ∈ uni G) : ∀ y ∈ derived G st h A, y ∈ uni G := by
  intro y hy
  unfold derived at hy
  rw [List.mem_flatMap] at hy
  obtain ⟨it, hit, hy⟩ := hy
  cases it with
  | r w u => simp at hy
  | b u =>
    have hu := mem_uni_b.mp (hA _ hit)
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at hy
    rcases hy with ⟨w, ⟨hw, _⟩, hy⟩ | ⟨p, hp, hy⟩
    · by_cases c1 : (G.anc h (st.rho w) && st.rho w != h) = true
      · simp only [c1, if_true, List.mem_singleton] at hy
        subst hy; exact mem_uni_b.mpr (wf.rho w hw)
      · by_cases c2 : (!G.anc h (st.rho w)) = true
        · simp [c1, c2] at hy
          subst hy; exact mem_uni_r.mpr ⟨hw, hu⟩
        · simp [c1, c2] at hy
    · obtain ⟨pw, pu⟩ := wf.ent u p.1 p.2 hp
      by_cases c1 : (!G.anc h p.1) = true
      · simp [c1] at hy
        subst hy; exact mem_uni_r.mpr ⟨pw, pu⟩
      · by_cases c2 : (st.rho p.1 != h) = true
        · simp [c1, c2] at hy
          subst hy; exact mem_uni_b.mpr (wf.rho _ pw)
        · simp [c1, c2] at hy

theorem closureIter_uni {G : Flow} {st : CState} {h : Nat} (wf : Wf G st) (k : Nat) :
    ∀ x ∈ closureIter G st h k, x ∈ uni G := by
  induction k with
  | zero =>
    intro x hx
    simp only [closureIter, List.mem_eraseDups, List.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    simp only [seeds, List.mem_map, List.mem_filter] at hg
    obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hg
    exact mem_uni_b.mpr (wf.rho v hv)
  | succ k ih =>
    intro x hx
    simp only [closureIter, List.mem_eraseDups, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact derived_uni wf ih x hx

theorem closureIter_succ_sub (G : Flow) (st : CState) (h k : Nat) :
    ∀ x ∈ closureIter G st h k, x ∈ closureIter G st h (k + 1) :=
  fun _ hx => List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hx))

theorem closureIter_le_sub (G : Flow) (st : CState) (h : Nat) {k m : Nat} (le : k ≤ m) :
    ∀ x ∈ closureIter G st h k, x ∈ closureIter G st h m := by
  induction le with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun x hx => closureIter_succ_sub G st h _ x (ih x hx)

theorem countP_strict {α : Type} {l : List α} {p q : α → Bool}
    (sub : ∀ x ∈ l, p x = true → q x = true) {x : α} (hx : x ∈ l) (hq : q x = true)
    (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    have sub' : ∀ z ∈ l, p z = true → q z = true := fun z hz => sub z (List.mem_cons_of_mem _ hz)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with e | m
    · subst e
      have := List.countP_mono_left sub'
      simp [hp, hq]; omega
    · have := ih sub' m
      have hy := sub y (by simp)
      by_cases py : p y = true
      · simp [py, hy py]; omega
      · by_cases qy : q y = true
        · simp [py, qy]; omega
        · simp [py, qy]; omega

/-- The least-closure iterate stabilises within the size of the finite item universe. -/
theorem closureIter_stabilises {G : Flow} {st : CState} {h : Nat} (wf : Wf G st) :
    ∃ k, k ≤ (uni G).length ∧ ∀ x ∈ closureIter G st h (k + 1), x ∈ closureIter G st h k := by
  apply Classical.byContradiction
  intro no
  have step : ∀ k, k ≤ (uni G).length → ∃ x ∈ closureIter G st h (k + 1), x ∉ closureIter G st h k := by
    intro k hk
    apply Classical.byContradiction
    intro none
    exact no ⟨k, hk, fun x hx => Classical.byContradiction fun nx => none ⟨x, hx, nx⟩⟩
  have grow : ∀ k, k ≤ (uni G).length + 1 →
      k ≤ (uni G).countP (fun x => decide (x ∈ closureIter G st h k)) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      obtain ⟨x, hx1, hx0⟩ := step k (by omega)
      have strict := countP_strict (l := uni G)
        (p := fun x => decide (x ∈ closureIter G st h k))
        (q := fun x => decide (x ∈ closureIter G st h (k + 1)))
        (fun y _ hy => by
          simp only [decide_eq_true_eq] at hy ⊢
          exact closureIter_succ_sub G st h k y hy)
        (x := x) (closureIter_uni wf (k + 1) x hx1) (by simpa using hx1) (by simpa using hx0)
      omega
  have top := grow ((uni G).length + 1) (Nat.le_refl _)
  have bound := List.countP_le_length (p := fun x => decide (x ∈ closureIter G st h ((uni G).length + 1)))
    (l := uni G)
  omega

theorem closureIter_stable_from {G : Flow} {st : CState} {h k : Nat}
    (stable : ∀ x ∈ closureIter G st h (k + 1), x ∈ closureIter G st h k) :
    ∀ m, k ≤ m → ∀ x ∈ closureIter G st h m, x ∈ closureIter G st h k := by
  intro m le
  induction le with
  | refl => exact fun _ hx => hx
  | step _ ih =>
    rename_i m
    intro x hx
    simp only [closureIter, List.mem_eraseDups, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact stable x (List.mem_eraseDups.mpr (List.mem_append.mpr
        (Or.inr (derived_mono G st h ih x hx))))

/-- With a well-formed state the fuel-bounded closure is exactly the least closed set. -/
theorem closureIter_fuel_exact {G : Flow} {st : CState} {h : Nat} (wf : Wf G st) :
    ∀ x, x ∈ closureIter G st h ((uni G).length + 1) ↔ Fact G st h x := by
  obtain ⟨k, hk, stable⟩ := closureIter_stabilises (h := h) wf
  have fromk := closureIter_stable_from stable ((uni G).length + 1) (by omega)
  apply closureIter_exact
  intro x hx
  have h1 : x ∈ closureIter G st h (k + 1) :=
    List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr
      (derived_mono G st h (fun y hy => fromk y hy) x hx)))
  exact closureIter_le_sub G st h (by omega) x (stable x h1)

/-- Executable closure with a generous fuel bound. -/
def closure (G : Flow) (st : CState) (h : Nat) : List Item :=
  closureIter G st h ((uni G).length + 1)

def bodyOf (items : List Item) : List Nat :=
  (items.filterMap fun it => match it with | .b g => some g | .r _ _ => none).eraseDups

def recordsOf (items : List Item) : List (Nat × Nat) :=
  (items.filterMap fun it => match it with | .r w u => some (w, u) | .b _ => none).eraseDups

/-- Process one vertex `h` (reverse preorder step). -/
def step (G : Flow) (st : CState) (h : Nat) : CState :=
  let items := closure G st h
  let body := bodyOf items
  let recs := recordsOf items
  let hasSelf := G.edge h h
  { rho := fun v => if body.contains (st.rho v) then h else st.rho v
    hdr := fun v => if body.contains v && v != h then some h else st.hdr v
    typ := fun v =>
      if v == h then
        (if !recs.isEmpty then .irreducible
         else if !body.isEmpty then .reducible
         else if hasSelf then .self else .nonheader)
      else st.typ v
    ent := fun v => if v == h then recs else st.ent v }

theorem mem_bodyOf {items : List Item} {g : Nat} : g ∈ bodyOf items ↔ Item.b g ∈ items := by
  unfold bodyOf
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, e⟩
    cases it with
    | b g' => cases e; exact hit
    | r w u => cases e
  · intro h; exact ⟨.b g, h, rfl⟩

/-- `h` gets a non-empty body exactly when it has a back-edge seed. -/
theorem body_exists_iff (G : Flow) (st : CState) (h : Nat) :
    (∃ g, g ∈ bodyOf (closure G st h)) ↔ seeds G st h ≠ [] := by
  constructor
  · rintro ⟨g, hg⟩
    exact fact_seeds_ne (closureIter_sound G st h _ _ (mem_bodyOf.mp hg))
  · intro ne
    cases hs : seeds G st h with
    | nil => exact absurd hs ne
    | cons g gs =>
      exact ⟨g, mem_bodyOf.mpr (closureIter_seeds G st h _ (List.mem_map.mpr ⟨g, by simp [hs], rfl⟩))⟩

theorem mem_recordsOf {items : List Item} {w u : Nat} :
    (w, u) ∈ recordsOf items ↔ Item.r w u ∈ items := by
  unfold recordsOf
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, e⟩
    cases it with
    | b g => cases e
    | r w' u' => cases e; exact hit
  · intro h; exact ⟨.r w u, h, rfl⟩

theorem step_typ_irreducible_iff (G : Flow) (st : CState) (h : Nat) :
    (step G st h).typ h = .irreducible ↔ recordsOf (closure G st h) ≠ [] := by
  simp only [step, beq_self_eq_true, if_true]
  by_cases e : recordsOf (closure G st h) = []
  · simp only [e, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false, ne_eq,
      not_true_eq_false, iff_false]
    split <;> try split
    all_goals intro c; cases c
  · simp [e]

/-- A step never changes `typ`/`ent` at any vertex other than the one it processes. -/
theorem step_frame (G : Flow) (st : CState) (h v : Nat) (hv : v ≠ h) :
    (step G st h).typ v = st.typ v ∧ (step G st h).ent v = st.ent v := by
  unfold step
  have hb : (v == h) = false := by simpa using hv
  simp [hb]

theorem step_ent_self (G : Flow) (st : CState) (h : Nat) :
    (step G st h).ent h = recordsOf (closure G st h) := by
  simp only [step, beq_self_eq_true, if_true]

/-- A step never writes `ent` outside the single vertex it processes, so folding over a list that
never contains `v` leaves `v`'s entry exactly as it started. -/
theorem foldl_ent_outside (G : Flow) (O : List Nat) (st : CState) (v : Nat) (hv : v ∉ O)
    (base : st.ent v = []) : (O.foldl (step G) st).ent v = [] := by
  induction O generalizing st with
  | nil => exact base
  | cons h rest ih =>
    simp only [List.mem_cons, not_or] at hv
    refine ih (step G st h) hv.2 ?_
    exact (step_frame G st h v hv.1).2.trans base

/-- `typ v = IRREDUCIBLE` exactly when `v` holds re-entry records, maintained across any run of
the construction. The base fact the atomicity/fallback clause needs: when no vertex is
`IRREDUCIBLE`, every `ent` is empty, so the irreducible collapse's dispatch never has any
records to consult. -/
theorem foldl_typ_ent_iff (G : Flow) (O : List Nat) (st : CState) (v : Nat)
    (base : st.typ v = .irreducible ↔ st.ent v ≠ []) :
    (O.foldl (step G) st).typ v = .irreducible ↔ (O.foldl (step G) st).ent v ≠ [] := by
  induction O generalizing st with
  | nil => exact base
  | cons h rest ih =>
    apply ih
    by_cases hv : v = h
    · subst hv; rw [step_ent_self]; exact step_typ_irreducible_iff G st v
    · obtain ⟨ht, he⟩ := step_frame G st h v hv
      rw [ht, he]; exact base

/-- A recorded re-entry forces a back-edge seed, so irreducible headers are headers. -/
theorem records_ne_seeds {G : Flow} {st : CState} {h : Nat}
    (ne : recordsOf (closure G st h) ≠ []) : seeds G st h ≠ [] := by
  cases hr : recordsOf (closure G st h) with
  | nil => exact absurd hr ne
  | cons p ps =>
    have : p ∈ recordsOf (closure G st h) := by simp [hr]
    obtain ⟨w, u⟩ := p
    exact fact_seeds_ne (closureIter_sound G st h _ _ (mem_recordsOf.mp this))

/-- `h` is typed as a (reducible or irreducible) header exactly when it has a non-self
back-edge seed; otherwise it is a SELF or non-header vertex. -/
theorem step_typ_header_iff (G : Flow) (st : CState) (h : Nat) :
    ((step G st h).typ h = .reducible ∨ (step G st h).typ h = .irreducible) ↔
      seeds G st h ≠ [] := by
  rw [← body_exists_iff]
  simp only [step, beq_self_eq_true, if_true]
  by_cases hr : recordsOf (closure G st h) = []
  · by_cases hb : bodyOf (closure G st h) = []
    · simp [hr, hb]
      split <;> simp
    · have : ∃ g, g ∈ bodyOf (closure G st h) := by
        cases hh : bodyOf (closure G st h) with
        | nil => exact absurd hh hb
        | cons g gs => exact ⟨g, by simp⟩
      simp [hr, hb, this]
  · have : ∃ g, g ∈ bodyOf (closure G st h) := by
      have := records_ne_seeds hr
      exact (body_exists_iff G st h).mpr this
    simp [hr, this]

/-- Every recorded re-entry `(w,u)` is a graph edge. -/
def EntEdge (G : Flow) (st : CState) : Prop :=
  ∀ g w u, (w, u) ∈ st.ent g → G.edge w u = true

theorem fact_record_edge {G : Flow} {st : CState} {h : Nat} (inv : EntEdge G st) {w u : Nat}
    (fact : Fact G st h (.r w u)) : G.edge w u = true := by
  cases fact with
  | record _ _ plain _ =>
    simp only [Flow.plain, Bool.and_eq_true] at plain
    exact plain.1.1
  | inherit _ mem _ => exact inv _ _ _ mem

theorem entEdge_init (G : Flow) : EntEdge G CState.init := by
  intro g w u h; simp [CState.init] at h

theorem entEdge_step {G : Flow} {st : CState} (inv : EntEdge G st) (h : Nat) :
    EntEdge G (step G st h) := by
  intro g w u mem
  simp only [step] at mem
  by_cases e : g = h
  · subst e
    simp only [beq_self_eq_true, if_true] at mem
    exact fact_record_edge inv (closureIter_sound G st g _ _ (mem_recordsOf.mp mem))
  · have : (g == h) = false := by simpa using e
    simp only [this] at mem
    exact inv g w u mem

/-- A SELF header is a separate type: no back-edge seed and a self edge. -/
theorem step_typ_self_iff (G : Flow) (st : CState) (h : Nat) :
    (step G st h).typ h = .self ↔ seeds G st h = [] ∧ G.edge h h = true := by
  have bodyEmpty : bodyOf (closure G st h) = [] ↔ seeds G st h = [] := by
    constructor
    · intro e
      apply Classical.byContradiction
      intro ne
      obtain ⟨g, hg⟩ := (body_exists_iff G st h).mpr ne
      rw [e] at hg; cases hg
    · intro e
      cases hb : bodyOf (closure G st h) with
      | nil => rfl
      | cons g gs =>
        exact absurd e ((body_exists_iff G st h).mp ⟨g, by rw [hb]; simp⟩)
  have recEmpty : seeds G st h = [] → recordsOf (closure G st h) = [] := by
    intro e
    cases hr : recordsOf (closure G st h) with
    | nil => rfl
    | cons p ps => exact absurd e (records_ne_seeds (by rw [hr]; simp))
  simp only [step, beq_self_eq_true, if_true]
  by_cases hs : seeds G st h = []
  · have hb := bodyEmpty.mpr hs
    have hr := recEmpty hs
    by_cases he : G.edge h h = true
    · simp [hr, hb, hs, he]
    · simp [hr, hb, hs, he]
  · have hb : bodyOf (closure G st h) ≠ [] := fun e => hs (bodyEmpty.mp e)
    by_cases hr : recordsOf (closure G st h) = []
    · simp [hr, hb, hs]
    · simp [hr, hs]

def collapse (G : Flow) (order : List Nat) : CState :=
  order.foldl (step G) CState.init

theorem entEdge_collapse (G : Flow) (order : List Nat) : EntEdge G (collapse G order) := by
  unfold collapse
  suffices ∀ st, EntEdge G st → EntEdge G (order.foldl (step G) st) from this _ (entEdge_init G)
  induction order with
  | nil => exact fun _ h => h
  | cons a rest ih => exact fun st h => ih _ (entEdge_step h a)

/-- Maintained across the whole construction: a vertex is typed `IRREDUCIBLE` exactly when it
holds re-entry records. In particular, if no vertex ends up `IRREDUCIBLE`, every `ent` is empty
everywhere, so the construction's dispatch never has any records to fall back on. -/
theorem collapse_typ_irreducible_iff_ent (G : Flow) (O : List Nat) (v : Nat) :
    (collapse G O).typ v = .irreducible ↔ (collapse G O).ent v ≠ [] := by
  unfold collapse
  exact foldl_typ_ent_iff G O CState.init v (by simp [CState.init])

/-- A vertex outside the processing order never accumulates re-entry records: `ent` stays empty
there throughout the whole construction. -/
theorem collapse_ent_outside (G : Flow) (O : List Nat) (v : Nat) (hv : v ∉ O) :
    (collapse G O).ent v = [] := by
  unfold collapse
  exact foldl_ent_outside G O CState.init v hv (by simp [CState.init])


/-- Four-vertex witness: complete digraph minus `1<-?` edges as in the paper. -/
def witnessEdge (a b : Nat) : Bool :=
  (a == 1 && (b == 2 || b == 3)) || (a == 2 && (b == 1 || b == 3 || b == 4)) ||
  (a == 3 && (b == 1 || b == 2 || b == 4)) || (a == 4 && (b == 1 || b == 2 || b == 3))

def witnessA : Flow where
  verts := [1, 2, 3, 4]
  edge := witnessEdge
  pre := fun v => v
  post := fun v => 9 - v
  parent := fun v => if v == 1 then none else some (v - 1)

/-- Order B: tree 1 → 3 → 2 → 4. -/
def witnessB : Flow where
  verts := [1, 2, 3, 4]
  edge := witnessEdge
  pre := fun v => if v == 2 then 3 else if v == 3 then 2 else v
  post := fun v => if v == 2 then 7 else if v == 3 then 8 else if v == 1 then 9 - 1 + 0 else 5
  parent := fun v => if v == 1 then none else if v == 3 then some 1 else if v == 2 then some 3 else some 2

/-- Transitive member set of `h` under the immediate-header map (fuel-bounded chain walk). -/
def reaches (st : CState) (fuel v h : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 => v == h || (match st.hdr v with | some p => reaches st f p h | none => false)

def members (G : Flow) (st : CState) (h : Nat) : List Nat :=
  G.verts.filter fun v => reaches st (G.verts.length + 1) v h

def isHeader (st : CState) (h : Nat) : Bool := st.typ h != .nonheader && st.typ h != .self

/-- Canonical-looking loop family before the common-entry reduction. -/
def family (G : Flow) (st : CState) : List (List Nat) :=
  (G.verts.filter (isHeader st)).map (members G st)

set_option maxRecDepth 100000 in
theorem witnessA_entries : (collapse witnessA [4, 3, 2, 1]).ent 3 = [(2, 4)] ∧
    (collapse witnessA [4, 3, 2, 1]).ent 2 = [(1, 3)] ∧
    (collapse witnessA [4, 3, 2, 1]).typ 1 = .reducible := by decide

set_option maxRecDepth 100000 in
/-- Before any common-entry reduction the two DFS orders of the four-vertex witness give
different loop families: `{3,4}` is a loop only for order A. -/
theorem witness_families_differ :
    [3, 4] ∈ family witnessA (collapse witnessA [4, 3, 2, 1]) ∧
    [3, 4] ∉ family witnessB (collapse witnessB [4, 2, 3, 1]) := by decide

theorem witnessA_closure_stable : ∀ h ∈ witnessA.verts,
    ∀ x ∈ derived witnessA CState.init h (closureIter witnessA CState.init h 4),
      x ∈ closureIter witnessA CState.init h 4 := by decide

end LNF.Irreducible
