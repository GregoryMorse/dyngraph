module
public import CandidatePopulate
public import PopValidity

@[expose] public section

/-! A recorded pop's direct completed child makes its vertex an already
present rest-map key. Thus overrides add no keys outside the order. -/
namespace DynamicLexBFS.CandidateRest
open CandidateTree CandidatePopulate History
variable {α : Type}

theorem rest_keys (h : View α) (hv : PopValidity.Valid (forget h)) (v : α) :
    v ∈ (restAssignments h).map Prod.fst ↔ v ∈ selected h := by
  induction h with
  | cell i C => simp [restAssignments,selected]
  | done i w t => rfl
  | branch i k t cache l r ihl ihr =>
    cases k with
    | root =>
      simp only [restAssignments,List.append_nil,List.map_append,List.mem_append,selected]
      exact or_congr (ihl hv.1) (ihr hv.2)
    | hit w =>
      simp only [restAssignments,List.append_nil,List.map_append,List.mem_append,selected]
      exact or_congr (ihl hv.1) (ihr hv.2)
    | pop w =>
      have hl : PopValidity.Valid (forget l) := hv.1.symm ▸ True.intro
      have hw : w ∈ selected l := by
        rw [selected_projection,hv.1]
        exact List.mem_singleton_self _
      simp only [restAssignments,List.map_append,List.mem_append,List.map_cons,
        List.map_nil,List.mem_singleton,selected]
      rw [ihl hl,ihr hv.2]
      constructor
      · rintro (h | h)
        · exact h
        · subst v
          exact Or.inl hw
      · exact Or.inl

variable [DecidableEq α]

theorem rest_domain (h : View α) (hv : PopValidity.Valid (forget h)) (v : α) :
    (run empty h).1.rest v=none ↔ v ∉ selected h := by
  rw [(built_correct h).2,RawMapCheck.build_domain,rest_keys h hv v]

theorem checked_selected (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (h : View α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (NamedVerifier.check succ r V order (forget h)).1=true) :
    selected h=order := by
  have he := (NamedVerifier.check_correct_cost E succ r V order (forget h) hr hn hc ho ha hs).1.mp hy
  rw [selected_projection]
  exact (CertificateIntervals.stored_orders E r V order (forget h) hr hn ho.2.2.2 he).1

theorem checked_domain (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (h : View α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hy : (NamedVerifier.check succ r V order (forget h)).1=true) (v : α) :
    (run empty h).1.rest v=none ↔ v ∉ order := by
  have he := (NamedVerifier.check_correct_cost E succ r V order (forget h) hr hn hc ho ha hs).1.mp hy
  rw [rest_domain h (PopValidity.stored_valid E r V order (forget h) he),
    checked_selected E succ r V order h hr hn hc ho ha hs hy]

end DynamicLexBFS.CandidateRest
