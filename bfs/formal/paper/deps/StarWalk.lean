module
public import StarTree

@[expose] public section

namespace DynamicLexBFS.StarWalk
open History CertificateIndex StarTree

structure Result where
  answer : Nat
  visits : Nat

def plain (F : MemoWalk.Forest) (x : Nat) : Result :=
  if _hp : F.later x then
    let parent := plain F (F.parent x)
    ⟨parent.answer,parent.visits+1⟩
  else ⟨x,1⟩
termination_by F.height x
decreasing_by exact F.decreases x _hp

theorem plain_step (F : MemoWalk.Forest) (x : Nat) (hp : F.later x = true) :
    plain F x = ⟨(plain F (F.parent x)).answer,(plain F (F.parent x)).visits+1⟩ := by
  rw [plain, dite_eq_left hp]

theorem plain_stop (F : MemoWalk.Forest) (x : Nat) (hp : F.later x = false) :
    plain F x = ⟨x,1⟩ := by
  rw [plain, dite_eq_right (by simp [hp])]

theorem plain_answer (F : MemoWalk.Forest) (x : Nat) :
    (plain F x).answer = MemoWalk.target F x := by
  induction hx : F.height x using Nat.strongRecOn generalizing x with
  | ind height ih =>
    by_cases hp : F.later x = true
    · have hl := F.decreases x hp
      have hs := ih (F.height (F.parent x)) (by omega) (F.parent x) rfl
      rw [plain_step F x hp]
      change (plain F (F.parent x)).answer = MemoWalk.target F x
      rw [MemoWalk.target, dite_eq_left hp]
      exact hs
    · have hf : F.later x = false := Bool.eq_false_iff.mpr hp
      rw [plain_stop F x hf]
      rw [MemoWalk.target, dite_eq_right hp]

def selected (q : Node Nat) : Bool :=
  match q.subtree with
  | .done _ t => decide (1 < t)
  | _ => false

def starts (sub : Tree Nat) (i p born : Nat) : List Nat :=
  ((enumerate sub i p born).filter selected).map Node.id

def doneVertex (q : Node Nat) : Nat :=
  match q.subtree with
  | .done v _ => v
  | _ => 0

def startVertices (sub : Tree Nat) (i p born : Nat) : List Nat :=
  ((enumerate sub i p born).filter selected).map doneVertex

def profile (h : Tree Nat) (ids : List Nat) : List Nat :=
  ids.map (fun i => (plain (forest h 1) i).visits)

def predicted (d : Nat) : List Nat → List Nat
  | [] => []
  | [_] => [d]
  | _ :: w :: ws => (d+1) :: predicted (d+1) (w :: ws)

theorem self_member (sub : Tree Nat) (i p born : Nat) :
    (⟨i,p,born,sub⟩ : Node Nat) ∈ enumerate sub i p born := by
  cases sub <;> simp [enumerate]

theorem left_cover (h : Tree Nat) (k : Kind Nat) (t : Nat) (cache : List Nat)
    (l r : Tree Nat) (i p born : Nat)
    (hc : ∀ q ∈ enumerate (.branch k t cache l r) i p born,
      q ∈ enumerate h 1 0 0) :
    ∀ q ∈ enumerate l (i+1) i t, q ∈ enumerate h 1 0 0 := by
  intro q hq
  apply hc
  simp only [enumerate, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl hq)

theorem right_cover (h : Tree Nat) (k : Kind Nat) (t : Nat) (cache : List Nat)
    (l r : Tree Nat) (i p born : Nat)
    (hc : ∀ q ∈ enumerate (.branch k t cache l r) i p born,
      q ∈ enumerate h 1 0 0) :
    ∀ q ∈ enumerate r (i+1+Size.nodes l) i t, q ∈ enumerate h 1 0 0 := by
  intro q hq
  apply hc
  simp only [enumerate, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr hq)

theorem node_step (h : Tree Nat) (q : Node Nat) (hq : q ∈ enumerate h 1 0 0)
    (ht : 1 < q.born) :
    (plain (forest h 1) q.id).visits = (plain (forest h 1) q.parent).visits+1 := by
  have hf := forest_member h 1 q hq
  have hl : (forest h 1).later q.id = true := by rw [hf.2]; simpa using ht
  rw [plain_step _ _ hl, hf.1]

theorem node_stop (h : Tree Nat) (q : Node Nat) (hq : q ∈ enumerate h 1 0 0)
    (ht : q.born ≤ 1) : (plain (forest h 1) q.id).visits = 1 := by
  have hf := forest_member h 1 q hq
  have hl : (forest h 1).later q.id = false := by rw [hf.2]; simp; omega
  rw [plain_stop _ _ hl]

theorem starts_branch (k : Kind Nat) (t : Nat) (cache : List Nat)
    (l r : Tree Nat) (i p born : Nat) :
    starts (.branch k t cache l r) i p born =
      starts l (i+1) i t ++ starts r (i+1+Size.nodes l) i t := by
  simp only [starts, enumerate, List.filter_cons, selected, Bool.false_eq_true,
    ite_false, List.filter_append, List.map_append]

theorem starts_done (v t i p born : Nat) (ht : 1 < t) :
    starts (.done v t) i p born = [i] := by
  simp [starts, enumerate, selected, ht]

theorem starts_empty (i p born : Nat) : starts (.cell []) i p born = [] := by
  rfl

theorem chain_profile (h : Tree Nat) (L : List Nat) (t i p born d : Nat)
    (ht : 1 < t)
    (hc : ∀ q ∈ enumerate (chain t L) i p born, q ∈ enumerate h 1 0 0)
    (hd : (plain (forest h 1) i).visits = d) :
    profile h (starts (chain t L) i p born) = predicted d L := by
  induction L generalizing t i p born d with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil =>
      rw [chain, starts_done v t i p born ht]
      simpa only [profile, List.map_cons, List.map_nil, predicted] using
        congrArg (fun z => [z]) hd
    | cons w ws =>
      change ∀ q ∈ enumerate
        (.branch (.pop v) t [] (.done v t) (chain (t+1) (w :: ws))) i p born,
        q ∈ enumerate h 1 0 0 at hc
      have hlc := left_cover h (.pop v) t [] (.done v t) (chain (t+1) (w :: ws)) i p born hc
      have hrc := right_cover h (.pop v) t [] (.done v t) (chain (t+1) (w :: ws)) i p born hc
      have hlm := hlc ⟨i+1,i,t,.done v t⟩ (self_member (.done v t) (i+1) i t)
      have hrm := hrc ⟨i+2,i,t,chain (t+1) (w :: ws)⟩
        (self_member (chain (t+1) (w :: ws)) (i+2) i t)
      have hlv := node_step h ⟨i+1,i,t,.done v t⟩ hlm ht
      have hrv := node_step h ⟨i+2,i,t,chain (t+1) (w :: ws)⟩ hrm ht
      change (plain (forest h 1) (i+1)).visits = (plain (forest h 1) i).visits+1 at hlv
      change (plain (forest h 1) (i+2)).visits = (plain (forest h 1) i).visits+1 at hrv
      rw [hd] at hlv hrv
      have hi := ih (t+1) (i+2) i t (d+1) (by omega) hrc hrv
      have hs : starts (chain t (v :: w :: ws)) i p born =
          (i+1) :: starts (chain (t+1) (w :: ws)) (i+2) i t := by
        rw [chain, starts_branch, starts_done v t (i+1) i t ht]
        rfl
      rw [hs]
      change (plain (forest h 1) (i+1)).visits ::
          profile h (starts (chain (t+1) (w :: ws)) (i+2) i t) =
        (d+1) :: predicted (d+1) (w :: ws)
      rw [hlv, hi]


theorem starts_done_early (v t i p born : Nat) (ht : t ≤ 1) :
    starts (.done v t) i p born = [] := by
  simp [starts, enumerate, selected, Nat.not_lt_of_ge ht]

theorem actual_chain_cover (m : Nat) :
    ∀ q ∈ enumerate (chain 2 (leaves m)) 4 3 1,
      q ∈ enumerate (StarGraph.certificate (m+2)) 1 0 0 := by
  have hroot : ∀ q ∈ enumerate
      (.branch .root 0 [] (.done 0 1)
        (.branch (.hit 0) 1 [] (chain 2 (leaves m)) (.cell []))) 1 0 0,
      q ∈ enumerate (StarGraph.certificate (m+2)) 1 0 0 := by
    rw [← certificate_formula m]
    exact fun _ hq => hq
  have hhit := right_cover (StarGraph.certificate (m+2)) .root 0 [] (.done 0 1)
    (.branch (.hit 0) 1 [] (chain 2 (leaves m)) (.cell [])) 1 0 0 hroot
  exact left_cover (StarGraph.certificate (m+2)) (.hit 0) 1 [] (chain 2 (leaves m))
    (.cell []) 3 1 0 hhit

theorem actual_starts (m : Nat) :
    starts (StarGraph.certificate (m+2)) 1 0 0 = starts (chain 2 (leaves m)) 4 3 1 := by
  rw [certificate_formula, starts_branch, starts_done_early 0 1 2 1 0 (by decide),
    List.nil_append, starts_branch, starts_empty, List.append_nil]
  simp only [Size.nodes]

theorem actual_profile (m : Nat) :
    profile (StarGraph.certificate (m+2))
        (starts (StarGraph.certificate (m+2)) 1 0 0) = predicted 1 (leaves m) := by
  have hc := actual_chain_cover m
  have hm := hc ⟨4,3,1,chain 2 (leaves m)⟩ (self_member (chain 2 (leaves m)) 4 3 1)
  have hv := node_stop (StarGraph.certificate (m+2)) ⟨4,3,1,chain 2 (leaves m)⟩ hm (Nat.le_refl 1)
  have hp := chain_profile (StarGraph.certificate (m+2)) (leaves m) 2 4 3 1 1
    (by decide) hc hv
  rw [actual_starts]
  exact hp

theorem vertices_branch (k : Kind Nat) (t : Nat) (cache : List Nat)
    (l r : Tree Nat) (i p born : Nat) :
    startVertices (.branch k t cache l r) i p born =
      startVertices l (i+1) i t ++ startVertices r (i+1+Size.nodes l) i t := by
  simp only [startVertices, enumerate, List.filter_cons, selected, Bool.false_eq_true,
    ite_false, List.filter_append, List.map_append]

theorem vertices_done (v t i p born : Nat) (ht : 1 < t) :
    startVertices (.done v t) i p born = [v] := by
  simp [startVertices, enumerate, selected, doneVertex, ht]

theorem chain_vertices (L : List Nat) (t i p born : Nat) (ht : 1 < t) :
    startVertices (chain t L) i p born = L := by
  induction L generalizing t i p born with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => exact vertices_done v t i p born ht
    | cons w ws =>
      rw [chain, vertices_branch, vertices_done v t (i+1) i t ht]
      change [v] ++ startVertices (chain (t+1) (w :: ws)) (i+2) i t = v :: w :: ws
      rw [ih (t+1) (i+2) i t (by omega)]
      rfl

theorem actual_start_vertices (m : Nat) :
    startVertices (StarGraph.certificate (m+2)) 1 0 0 = leaves m := by
  rw [certificate_formula, vertices_branch]
  change [] ++ startVertices
    (.branch (.hit 0) 1 [] (chain 2 (leaves m)) (.cell [])) 3 1 0 = leaves m
  rw [List.nil_append, vertices_branch]
  change startVertices (chain 2 (leaves m)) 4 3 1 ++ [] = leaves m
  rw [List.append_nil]
  exact chain_vertices (leaves m) 2 4 3 1 (by decide)

theorem all_sizes_start_vertices (n : Nat) (hn : 2 ≤ n) :
    startVertices (StarGraph.certificate n) 1 0 0 = (StarGraph.order n).drop 1 := by
  have he : n = (n-2)+2 := by omega
  have hb := actual_start_vertices (n-2)
  have ho := order_split (n-2)
  rw [← he] at hb ho
  rw [ho]
  exact hb

end DynamicLexBFS.StarWalk
