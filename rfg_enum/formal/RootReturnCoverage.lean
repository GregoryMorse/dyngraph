module
public import MomentInversionCorollary

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SinkSCC (E : V → V → Prop) (t : V) : Prop :=
  ∀ a b, SameSCC E t a → ¬ SameSCC E t b → ¬ E a b

theorem reachable_sink_scc {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (a : V) :
    ∃ t, Reach E a t ∧ SinkSCC E t := by
  classical
  obtain ⟨t, reachable, maximal⟩ := finite_acyclic_source (S := Reach E a)
    vertices complete (acyclic_reverse (strict_reach_acyclic E)) ⟨a, Reach.refl⟩
  refine ⟨t, reachable, ?_⟩
  intro u v member outside edge
  have toV : Reach E t v := Reach.tail member.1 edge
  have fromA := reach_trans reachable toV
  have notBack : ¬ Reach E v t := fun back => outside ⟨toV, back⟩
  exact maximal v fromA ⟨toV, notBack⟩

theorem sink_scc_forward_closed {E : V → V → Prop} {t v : V}
    (sink : SinkSCC E t) (path : Reach E t v) : SameSCC E t v := by
  induction path with
  | refl => exact sameSCC_refl E t
  | @tail a b _ edge ih =>
    by_cases member : SameSCC E t b
    · exact member
    · exact False.elim (sink a b ih member edge)

theorem source_reach_only {E : V → V → Prop} {h a : V}
    (source : Source E h) (path : Reach E a h) : a = h := by
  cases path with
  | refl => rfl
  | tail _ edge => exact False.elim (source _ edge)

theorem source_scc_singleton {E : V → V → Prop} {h v : V}
    (source : Source E h) (member : SameSCC E h v) : v = h :=
  source_reach_only source member.2

/-- Insert selected non-loop edges into the fixed header. The bit domain
excludes the header, so the singleton boundary has no fictitious bit. -/
def rootReturnRelation (E : V → V → Prop) (h : V)
    (bits : {v // v ≠ h} → Prop) (a b : V) : Prop :=
  E a b ∨ ∃ different : a ≠ h, b = h ∧ bits ⟨a, different⟩

def CoversProperSinks (E : V → V → Prop) (h : V)
    (bits : {v // v ≠ h} → Prop) : Prop :=
  ∀ t, t ≠ h → SinkSCC E t → ∃ v : {v // v ≠ h}, SameSCC E t v.val ∧ bits v

theorem root_return_erased {E : V → V → Prop} {h : V}
    (source : Source E h) (bits : {v // v ≠ h} → Prop) :
    eraseIncoming (rootReturnRelation E h bits) h = E := by
  funext a b
  apply propext
  constructor
  · intro ⟨different, edge⟩
    rcases edge with old | ⟨_, same, _⟩
    · exact old
    · exact False.elim (different same)
  · intro edge
    exact ⟨fun same => source a (same ▸ edge), Or.inl edge⟩

theorem root_return_loopless {E : V → V → Prop} {h : V}
    (loopless : Loopless E) (bits : {v // v ≠ h} → Prop) :
    Loopless (rootReturnRelation E h bits) := by
  intro v edge
  rcases edge with old | ⟨different, same, _⟩
  · exact loopless v old
  · exact different same

/-- Strong connectivity of an augmented single-source core implies
that every proper sink SCC contains a selected return-tail vertex. -/
theorem strong_root_returns_cover {E : V → V → Prop} {h : V}
    (source : Source E h) (bits : {v // v ≠ h} → Prop)
    (strong : Strong (rootReturnRelation E h bits)) : CoversProperSinks E h bits := by
  intro t different sink
  obtain ⟨xs, path⟩ := reach_has_path (strong t h)
  rcases walk_first_missing (F := E) (path_to_walk path) with all | missing
  · exact False.elim (different (source_reach_only source (walk_to_reach all)))
  · obtain ⟨_, _, u, v, _, before, edge, notOld, _⟩ := missing
    rcases edge with old | ⟨proper, _, selected⟩
    · exact False.elim (notOld old)
    · exact ⟨⟨u, proper⟩, sink_scc_forward_closed sink (walk_to_reach before), selected⟩

/-- Meeting every proper sink SCC suffices, including on a singleton:
every vertex either reaches the header already or reaches a selected
sink tail and then uses its return edge. -/
theorem covered_root_returns_strong {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E h) (bits : {v // v ≠ h} → Prop) (cover : CoversProperSinks E h bits) :
    Strong (rootReturnRelation E h bits) := by
  have oldReach : ∀ {a b}, Reach E a b → Reach (rootReturnRelation E h bits) a b :=
    fun path => reach_mono (fun _ _ edge => Or.inl edge) path
  have toRoot : ∀ a, Reach (rootReturnRelation E h bits) a h := by
    intro a
    obtain ⟨t, reachable, sink⟩ := reachable_sink_scc vertices complete a
    by_cases root : t = h
    · subst t
      exact oldReach reachable
    · obtain ⟨v, member, selected⟩ := cover t root sink
      exact Reach.tail (oldReach (reach_trans reachable member.1))
        (Or.inr ⟨v.property, rfl, selected⟩)
  intro a b
  exact reach_trans (toRoot a) (oldReach (flow b))

theorem root_returns_strong_iff {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (source : Source E h) (flow : Flow E h) (bits : {v // v ≠ h} → Prop) :
    Strong (rootReturnRelation E h bits) ↔ CoversProperSinks E h bits :=
  ⟨strong_root_returns_cover source bits, covered_root_returns_strong vertices complete flow bits⟩

/-- On a nontrivial source flow graph the header's singleton SCC is
not a sink. Hence the proper-sink formulation reduces to the manuscript's
all-sinks formulation precisely in its nontrivial range. -/
theorem source_root_not_sink {E : V → V → Prop} {h : V}
    (source : Source E h) (flow : Flow E h) (nontrivial : ∃ v, v ≠ h) : ¬ SinkSCC E h := by
  intro sink
  obtain ⟨v, different⟩ := nontrivial
  exact different (source_scc_singleton source (sink_scc_forward_closed sink (flow v)))

end ReducibleFlow.Formal

