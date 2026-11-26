module
public import VerifierSuite

@[expose] public section

/-! Candidate event trees retain their own node identities. Those
identities allow a separate check of supplied leaf/rest pointers. -/
namespace DynamicLexBFS.CandidateTree
open History
variable {α : Type}

inductive View (α : Type) where
  | cell (id : Nat) (members : List α)
  | done (id : Nat) (vertex : α) (time : Nat)
  | branch (id : Nat) (kind : Kind α) (time : Nat) (cache : List α)
      (left right : View α)
  deriving Repr

def root : View α → Nat
  | .cell i _ | .done i _ _ | .branch i _ _ _ _ _ => i

def forget : View α → Tree α
  | .cell _ C => .cell C
  | .done _ v t => .done v t
  | .branch _ k t cache l r => .branch k t cache (forget l) (forget r)

def ids : View α → List Nat
  | .cell i _ | .done i _ _ => [i]
  | .branch i _ _ _ l r => i :: (ids l++ids r)

def locations : View α → List (α × Nat)
  | .cell i C => C.map (fun v => (v,i))
  | .done i v _ => [(v,i)]
  | .branch _ _ _ _ l r => locations l++locations r

def selected : View α → List α
  | .cell _ _ => []
  | .done _ v _ => [v]
  | .branch _ _ _ _ l r => selected l++selected r

/-- Assignment stream: a singleton has a present None rest entry; a pop
overrides its completed left child's entry with the actual right handle. -/
def restAssignments : View α → List (α × Option Nat)
  | .cell _ _ => []
  | .done _ v _ => [(v,none)]
  | .branch _ k _ _ l r => restAssignments l++restAssignments r++
      match k with
      | .pop v => [(v,some (root r))]
      | _ => []

theorem location_vertices (h : View α) :
    (locations h).map Prod.fst=vertices (forget h) := by
  induction h with
  | cell i C => simp [locations,forget,vertices,List.map_map,Function.comp_def]
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [locations,List.map_append,forget,vertices,ihl,ihr]

theorem ids_length (h : View α) : (ids h).length=Size.nodes (forget h) := by
  induction h with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [ids,List.length_cons,List.length_append,forget,Size.nodes,ihl,ihr]
    omega

theorem root_member (h : View α) : root h ∈ ids h := by
  cases h <;> simp [root,ids]

theorem selected_projection (h : View α) :
    selected h = CertificateIntervals.project false (forget h) := by
  induction h with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [selected,forget,CertificateIntervals.project,ihl,ihr]

theorem selected_sublist (h : View α) : (selected h).Sublist (vertices (forget h)) := by
  induction h with
  | cell i C => exact List.nil_sublist _
  | done i v t => exact List.Sublist.refl _
  | branch i k t cache l r ihl ihr => exact ihl.append ihr

variable [DecidableEq α]

theorem checked_locations (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (h : View α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hcheck : (NamedVerifier.check succ r V order (forget h)).1=true) :
    ((locations h).map Prod.fst).Perm V ∧ ((locations h).map Prod.fst).Nodup := by
  have he := (NamedVerifier.check_correct_cost E succ r V order (forget h) hr hn hc ho ha hs).1.mp hcheck
  have hp := he.vertices.trans ((run_vertices E 1 order (Size.initial r V)).trans
    (Size.initial_vertices r V hr))
  rw [location_vertices]
  exact ⟨hp,hp.symm.nodup hn⟩

end DynamicLexBFS.CandidateTree
