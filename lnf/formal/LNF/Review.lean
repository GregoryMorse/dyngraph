module

import LNF.Reachability

public section

/-! A finite witness that a dominator recurrence needs a fixed-point convention.
The graph is 0 -> 1 -> 2 <-> 3.  Vertex 1 dominates both cyclic vertices,
but the equations alone also admit the smaller solution defined below. -/

set_option autoImplicit false

namespace LNF.Review

def exampleEdge (a b : Fin 4) : Prop :=
  (a = 0 /\ b = 1) \/ (a = 1 /\ b = 2) \/
    (a = 2 /\ b = 3) \/ (a = 3 /\ b = 2)

def weakDom (v w : Fin 4) : Prop :=
  w = 0 \/ w = v \/ (v = 3 /\ w = 2)

def strongDom (v w : Fin 4) : Prop :=
  weakDom v w \/ ((v = 2 \/ v = 3) /\ w = 1)

def DomRecurrence (D : Fin 4 -> Fin 4 -> Prop) : Prop :=
  forall v w, D v w <->
    if v = 0 then w = 0 else w = v \/ forall p, exampleEdge p v -> D p w

instance edgeDecidable (a b : Fin 4) : Decidable (exampleEdge a b) :=
  inferInstanceAs (Decidable ((a = 0 /\ b = 1) \/ (a = 1 /\ b = 2) \/
    (a = 2 /\ b = 3) \/ (a = 3 /\ b = 2)))

instance weakDecidable (v w : Fin 4) : Decidable (weakDom v w) :=
  inferInstanceAs (Decidable (w = 0 \/ w = v \/ (v = 3 /\ w = 2)))

instance strongDecidable (v w : Fin 4) : Decidable (strongDom v w) :=
  inferInstanceAs (Decidable (weakDom v w \/ ((v = 2 \/ v = 3) /\ w = 1)))

instance recurrenceDecidable (D : Fin 4 -> Fin 4 -> Prop) [forall v w, Decidable (D v w)] :
    Decidable (DomRecurrence D) :=
  inferInstanceAs (Decidable (forall v w, D v w <->
    if v = 0 then w = 0 else w = v \/ forall p, exampleEdge p v -> D p w))

theorem weak_is_fixed_point : DomRecurrence weakDom := by decide
theorem strong_is_fixed_point : DomRecurrence strongDom := by decide
theorem fixed_points_differ : Not (weakDom 2 1 <-> strongDom 2 1) := by decide

end LNF.Review
