module
public import GraphMeasure
public import StoredReadModel
public import TreeWeight

@[expose] public section

/-! Recompute the canonical history through stored recording, extract the
actual heap, and compare the candidate. The supplied order is valid, as
in the domain of the paper's pivot-tree definition. Charges include graph
measurement and extraction, and are selected indexed-operation counts. -/
namespace DynamicLexBFS.NamedVerifier
open History Completion
variable {α : Type} [DecidableEq α]

def record (succ : α → List α) (r : α) (V order : List α) :
    Option (Tree α) × Nat :=
  let measured := GraphMeasure.measure succ V
  let out := NamedInitial.search succ r V order
  match out.1 with
  | none => (none,measured.2+out.2+6)
  | some state =>
      let extracted := StoredReadModel.extract state
        (2*(measured.1.1+measured.1.2)+3) measured.1.1
      (extracted.1,measured.2+out.2+extracted.2+6)

theorem record_correct_cost (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    ∃ out, (record succ r V order).1 = some out ∧
      Equiv out (run E 1 order (Size.initial r V)) ∧
      TreeCompare.weight out ≤ 3*V.length+2*Size.arcs E V+3 ∧
      (record succ r V order).2 ≤ 64*Size.arcs E V+91*V.length+52 := by
  obtain ⟨state,hsearch,hmodel,_⟩ := NamedInitial.search_correct_cost E succ r V order hr hn ho ha hs
  have hsearchCost := NamedInitial.graph_charge E succ r V order hr hn hc ho ha hs
  have hmeasure := GraphMeasure.measure_correct_cost succ V
  rw [NamedInitial.row_work_arcs E succ V hn hc ha hs] at hmeasure
  have hsubset : ∀ v ∈ order, v ∈ V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have hnodes := Size.certificate_size_bound E r V order hr hn ho.2.1 hsubset
  have hvertices : (vertices (run E 1 order (Size.initial r V))).length=V.length :=
    ((run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V hr)).length_eq
  obtain ⟨out,hread,he,hreadCost⟩ := StoredReadModel.extract_correct_cost state order
    (run E 1 order (Size.initial r V)) (2*(V.length+Size.arcs E V)+3) V.length hmodel
    (RootHeader.search_safe succ r V order state hsearch) hnodes (by rw [hvertices]; exact Nat.le_refl _)
  refine ⟨out,?_,he,?_,?_⟩
  · simp only [record,hmeasure,hsearch]
    exact hread
  · have hclean := (run_sound E 1 order (Size.initial r V) (Size.initial_sound r V hr hn)).1
    have hw := TreeWeight.clean_weight_bound out (he.clean.mpr hclean)
    rw [StoredReadModel.equiv_nodes he,he.vertices.length_eq,hvertices] at hw
    omega
  · simp only [record,hmeasure,hsearch]
    rw [hvertices] at hreadCost
    omega

def check (succ : α → List α) (r : α) (V order : List α)
    (candidate : Tree α) : Bool × Nat :=
  let built := record succ r V order
  match built.1 with
  | none => (false,built.2+1)
  | some actual =>
      let compared := TreeCompare.compare actual candidate
      (compared.1,built.2+compared.2+1)

theorem check_correct_cost (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (candidate : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    ((check succ r V order candidate).1 = true ↔
      Equiv candidate (run E 1 order (Size.initial r V))) ∧
    (check succ r V order candidate).2 ≤
      80*Size.arcs E V+115*V.length+8*TreeCompare.weight candidate+77 := by
  obtain ⟨actual,hbuilt,he,hw,hcost⟩ := record_correct_cost E succ r V order hr hn hc ho ha hs
  constructor
  · simp only [check,hbuilt,TreeCompare.compare_correct]
    constructor
    · intro h
      exact h.symm.trans he
    · intro h
      exact he.trans h.symm
  · have hcomp := TreeCompare.compare_charge actual candidate
    simp only [check,hbuilt]
    omega

end DynamicLexBFS.NamedVerifier
