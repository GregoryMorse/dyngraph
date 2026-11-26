module
public import MemoWalk

@[expose] public section


/-! A finite indexed view of the ACTUAL History.Tree. A cell's birth time
is the time of its parent's split, not its own split or selection time.
Preorder numbers are dense mathematical names for existing node handles.
Constructing this view is specification/initialization work, not a scan
performed during fringe reconstruction. The stage consumes its stored array.
-/
namespace DynamicLexBFS.CertificateIndex
open History Size EventCharge
variable {α : Type}

structure Node (α : Type) where
  id : Nat
  parent : Nat
  born : Nat
  subtree : Tree α
  deriving Repr

def enumerate (h : Tree α) (i p born : Nat) : List (Node α) :=
  let self := Node.mk i p born h
  match h with
  | .cell _ | .done _ _ => [self]
  | .branch _ t _ l r => self ::
      (enumerate l (i+1) i t ++ enumerate r (i+1+nodes l) i t)

def compile (h : Tree α) : Array (Node α) := (enumerate h 1 0 0).toArray

def lookup (a : Array (Node α)) (i : Nat) : Option (Node α) :=
  if i = 0 then none else a[i-1]?

theorem enumerate_length (h : Tree α) (i p born : Nat) :
    (enumerate h i p born).length = nodes h := by
  induction h generalizing i p born with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp [enumerate, nodes, ihl, ihr]; omega

theorem enumerate_ids (h : Tree α) (i p born : Nat) :
    (enumerate h i p born).map Node.id = List.range' i (nodes h) := by
  induction h generalizing i p born with
  | cell _ => simp [enumerate, nodes]
  | done _ _ => simp [enumerate, nodes]
  | branch k t cache l r ihl ihr =>
    simp only [enumerate, List.map_cons, List.map_append, ihl, ihr]
    rw [List.range'_append_1]
    have hn : nodes (.branch k t cache l r) = (nodes l + nodes r) + 1 := by simp [nodes]; omega
    rw [hn, List.range'_succ]

theorem member_id_range (h : Tree α) (i p born : Nat) (v : Node α)
    (hv : v ∈ enumerate h i p born) : i ≤ v.id ∧ v.id < i + nodes h := by
  have hm : v.id ∈ List.range' i (nodes h) := by
    rw [← enumerate_ids h i p born]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  simpa using hm

theorem parent_before (h : Tree α) (i p born : Nat) (hp : p < i) (v : Node α)
    (hv : v ∈ enumerate h i p born) : v.parent < v.id := by
  induction h generalizing i p born with
  | cell _ => have he := List.mem_singleton.mp hv; subst v; exact hp
  | done _ _ => have he := List.mem_singleton.mp hv; subst v; exact hp
  | branch k t cache l r ihl ihr =>
    rcases List.mem_cons.mp hv with he | hm
    · subst v; exact hp
    · rcases List.mem_append.mp hm with hl | hr
      · exact ihl (i+1) i t (by omega) hl
      · exact ihr (i+1+nodes l) i t (by omega) hr

theorem lookup_compile (h : Tree α) (i : Nat) (v : Node α)
    (hv : lookup (compile h) i = some v) :
    v ∈ enumerate h 1 0 0 ∧ v.id = i := by
  have hi : i ≠ 0 := by intro he; simp [lookup,he] at hv
  have hg : (enumerate h 1 0 0)[i-1]? = some v := by
    simpa [lookup,compile,hi] using hv
  refine ⟨List.mem_of_getElem? hg, ?_⟩
  have hm := congrArg (Option.map Node.id) hg
  rw [← List.getElem?_map, enumerate_ids] at hm
  have hlen : i-1 < nodes h := by
    have hh := (List.getElem?_eq_some_iff.mp hg).1
    simpa only [enumerate_length] using hh
  simp [hlen] at hm
  omega

def storedForest (a : Array (Node α)) (T : Nat)
    (ordered : ∀ i v, lookup a i = some v → v.parent < i) : MemoWalk.Forest where
  parent := fun i => ((lookup a i).map Node.parent).getD 0
  height := id
  later := fun i => (lookup a i).any (fun v => decide (T < v.born))
  decreases := by
    intro i hi
    cases hv : lookup a i with
    | none => simp [hv] at hi
    | some v => simpa [hv] using ordered i v hv

theorem compile_ordered (h : Tree α) (i : Nat) (v : Node α)
    (hv : lookup (compile h) i = some v) : v.parent < i := by
  have hh := lookup_compile h i v hv
  simpa only [hh.2] using parent_before h 1 0 0 (by decide) v hh.1

def forest (h : Tree α) (T : Nat) : MemoWalk.Forest :=
  storedForest (compile h) T (compile_ordered h)

theorem lookup_member (h : Tree α) (v : Node α) (hv : v ∈ enumerate h 1 0 0) :
    lookup (compile h) v.id = some v := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have hlen : j < nodes h := by
    simpa only [enumerate_length] using (List.getElem?_eq_some_iff.mp hj).1
  have hm := congrArg (Option.map Node.id) hj
  rw [← List.getElem?_map, enumerate_ids] at hm
  have hid : v.id = j+1 := by simp [hlen] at hm; omega
  simpa [lookup,compile,hid] using hj

theorem forest_member (h : Tree α) (T : Nat) (v : Node α)
    (hv : v ∈ enumerate h 1 0 0) :
    (forest h T).parent v.id = v.parent ∧
    (forest h T).later v.id = decide (T < v.born) := by
  simp [forest,storedForest,lookup_member h v hv]

def postCut (h : Tree α) (T : Nat) : List Nat :=
  ((enumerate h 1 0 0).filter (fun v => decide (T < v.born))).map Node.id

theorem later_covered (h : Tree α) (T i : Nat) (hi : (forest h T).later i = true) :
    i ∈ postCut h T := by
  cases hv : lookup (compile h) i with
  | none => simp [forest, storedForest, hv] at hi
  | some v =>
    have hh := lookup_compile h i v hv
    have hl : T < v.born := by simpa [forest,storedForest,hv] using hi
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hh.1,by simpa using hl⟩,hh.2⟩

theorem later_node_count (h : Tree α) (T i p born : Nat) :
    ((enumerate h i p born).filter (fun v => decide (T < v.born))).length =
      (if T < born then 1 else 0) + 2 * laterEvents T h := by
  induction h generalizing i p born with
  | cell _ => simp [enumerate,laterEvents]; split <;> simp_all
  | done _ _ => simp [enumerate,laterEvents]; split <;> simp_all
  | branch k t cache l r ihl ihr =>
    simp only [enumerate, List.filter_cons, List.filter_append]
    split <;> simp only [List.length_cons, List.length_append, ihl, ihr, laterEvents]
    all_goals split <;> split <;> simp_all <;> omega

theorem postCut_length (h : Tree α) (T : Nat) :
    (postCut h T).length = 2 * laterEvents T h := by
  simp only [postCut,List.length_map,later_node_count]
  simp

/-- No abstract height/finite-cover hypothesis remains: both are derived
from the concrete indexed certificate. Answer semantics is strengthened in
the fringe module; here the operational memoized parent-walk bound is exact. -/
theorem certificate_walk_bound (h : Tree α) (T : Nat) (starts : List Nat) :
    (MemoWalk.batch (forest h T) starts (fun _ => none)).answers =
      starts.map (MemoWalk.target (forest h T)) ∧
    (MemoWalk.batch (forest h T) starts (fun _ => none)).visits ≤
      starts.length + 2 * laterEvents T h := by
  simpa only [postCut_length] using
    MemoWalk.batched_fringe_bound (forest h T) starts (postCut h T) (later_covered h T)

end DynamicLexBFS.CertificateIndex
