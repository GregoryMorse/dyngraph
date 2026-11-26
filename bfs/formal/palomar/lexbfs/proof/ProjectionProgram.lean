module
public import RootProgram

@[expose] public section

namespace DynamicLexBFS.ProjectionProgram
open History SliceMarks SpanAnnotation GenericForest
variable {α : Type}

/-- Output payloads contain only a vertex. Event fields stay in the input. -/
structure Result (α : Type) where
  forest : Forest α
  annotationVisits : Nat
  selectionVisits : Nat
  selectedNodes : Nat
  erasureVisits : Nat
  erasedNodes : Nat

def run (r : α) (h : Tree α) : Result α :=
  let ann := annotate h 0
  let selected := RootProgram.run r ann.tree
  let erased := mapProgram Mark.vertex selected.forest
  ⟨erased.forest,ann.visits,selected.visits,selected.emitted,
    erased.visits,erased.emitted⟩

def charge (out : Result α) :=
  out.annotationVisits + out.selectionVisits + out.selectedNodes +
    out.erasureVisits + out.erasedNodes + 1

def project (r : α) (h : Tree α) : Forest α := (run r h).forest

theorem forest_exact (r : α) (h : Tree α) :
    project r h = GenericForest.map Mark.vertex
      (RootProgram.run r (annotate h 0).tree).forest :=
  mapProgram_forest Mark.vertex _

theorem entries_exact (r : α) (h : Tree α) :
    entries (project r h) =
      (entries (RootProgram.run r (annotate h 0).tree).forest).map Mark.vertex := by
  rw [forest_exact, GenericForest.map_entries]

end DynamicLexBFS.ProjectionProgram
