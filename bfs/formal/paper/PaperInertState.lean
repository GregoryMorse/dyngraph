module
public import PaperReplayAgreement
public import PaperLexCore

@[expose] public section

/-! S02.correct / LEX:lem:noop / LEX:thm:correct. Transport the complete
maintained graph model across a replay-irrelevant edit. The new order, history,
parent and distance facts are derived rather than supplied by a caller. -/
namespace DynamicLexBFS.PaperInertState
open History Completion PaperReplayAgreement
variable {α : Type} [DecidableEq α]

theorem model_transport (E F : α → α → Bool) (r : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (ha : Ahead E F [] order) :
    PaperLexCore.Model F r V order state ∧
      run E 1 order (Size.initial r V) = run F 1 order (Size.initial r V) := by
  let aux := CircularCore.project r state.base
  have hold : AuxCore.Model E r V order aux := hm.core.core
  have hroot := rooted_congr E F r V order hr hn hold.core.core.rooted ha
  have hparents := parents_congr E F r V order hold.core.core.rooted ha
  have hmachine : LeafMachine.Model aux.base.core.machine order (run F 1 order (Size.initial r V)) := by
    rw [← hroot.2]
    exact hold.core.core.machine
  have horder : OrderCore.Model F r V order aux.base.core :=
    ⟨hroot.1,hmachine,hold.core.core.globalOrder,hold.core.core.registered⟩
  have hrank : RankCore.Model F r V order aux.base := ⟨horder,hold.core.rank⟩
  obtain ⟨d,hd,hfields⟩ := hold.values
  have hshort := shortest_congr E F r V order d hr hn hold.core.core.rooted hroot.1 hparents hd
  have hfieldsNew : AuxFields.Model aux.values order (ParentState.first F r order) d :=
    AuxFields.transport aux.values order _ _ d d hfields hparents (fun _ _ => rfl)
  have haux : AuxCore.Model F r V order aux := ⟨hrank,d,hshort,hfieldsNew⟩
  exact ⟨⟨⟨haux,hm.core.tree⟩,hm.bounds⟩,hroot.2⟩

theorem unchanged_graph (ins : Bool) (E : α → α → Bool) (x y : α) (he : E x y = ins) :
    Dynamic.update ins E x y = E := by
  funext u v
  by_cases hu : u = x
  · subst u
    by_cases hv : v = y
    · subst v
      simp only [Dynamic.update,ite_true,Dynamic.changed,he]
    · simp only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right hv]
  · exact congrFun (Dynamic.unchanged_tail ins E x y u hu) v

/-- If the changed tail is selected, its head has already been removed.
This condition concerns old input order positions, not a desired output. -/
def Ignored (x y : α) (seen todo : List α) : Prop :=
  ∀ pre post, todo = pre ++ x :: post → y ∈ seen ++ pre ++ [x]

theorem ignored_ahead (ins : Bool) (E : α → α → Bool) (x y : α) (seen todo : List α)
    (hi : Ignored x y seen todo) : Ahead E (Dynamic.update ins E x y) seen todo := by
  induction todo generalizing seen with
  | nil => trivial
  | cons p ps ih =>
    constructor
    · intro v hv
      by_cases hp : p = x
      · subst p
        have hy := hi [] ps rfl
        have hne : v ≠ y := by
          intro he
          subst v
          exact hv (by simpa only [List.append_nil] using hy)
        simp only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right hne]
      · exact (congrFun (Dynamic.unchanged_tail ins E x y p hp) v).symm
    · apply ih (seen ++ [p])
      intro pre post he
      have hh := hi (p :: pre) post (by simp only [he,List.cons_append])
      simpa only [List.append_assoc,List.singleton_append] using hh

omit [DecidableEq α] in
theorem ignored_unselected (x y : α) (order : List α) (hx : x ∉ order) : Ignored x y [] order := by
  intro pre post he
  exact False.elim (hx (he ▸ List.mem_append_right pre List.mem_cons_self))

omit [DecidableEq α] in
theorem ignored_self (x : α) (order : List α) : Ignored x x [] order := by
  intro pre post _
  exact List.mem_append_right _ (List.mem_singleton_self x)

theorem inert_unselected (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hx : x ∉ order) :
    PaperLexCore.Model (Dynamic.update ins E x y) r V order state ∧
      run E 1 order (Size.initial r V) = run (Dynamic.update ins E x y) 1 order (Size.initial r V) :=
  model_transport E _ r V order state hm hr hn
    (ignored_ahead ins E x y [] order (ignored_unselected x y order hx))

theorem inert_self (ins : Bool) (E : α → α → Bool) (r x : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) :
    PaperLexCore.Model (Dynamic.update ins E x x) r V order state ∧
      run E 1 order (Size.initial r V) = run (Dynamic.update ins E x x) 1 order (Size.initial r V) :=
  model_transport E _ r V order state hm hr hn
    (ignored_ahead ins E x x [] order (ignored_self x order))

end DynamicLexBFS.PaperInertState
