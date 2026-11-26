module
public import EdgeSlots

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def internalEdge {E : V → V → Prop} (f : V → Q) (q : Q) (e : DirectedEdge E)
    (first : f e.val.1 = q) (second : f e.val.2 = q) :
    DirectedEdge (inducedRelation E (fun x => f x = q)) :=
  ⟨(⟨e.val.1, first⟩, ⟨e.val.2, second⟩), e.property⟩

def externalEdge {E : V → V → Prop} (f : V → Q) (e : DirectedEdge E)
    (different : f e.val.1 ≠ f e.val.2) : DirectedEdge (quotientRelation E f) :=
  ⟨(f e.val.1, f e.val.2), different, e.val.1, e.val.2, rfl, rfl, e.property⟩

def fiberEdgeLabel {E : V → V → Prop} {f : V → Q} (ports : SeseInterface E f)
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩)
    (q : Q) (e : DirectedEdge E) (first : f e.val.1 = q) (second : f e.val.2 = q) : Bool × V :=
  let value := (inner q).label (internalEdge f q e first second)
  (value.1, value.2.val)

theorem fiber_edge_label_fiber {E : V → V → Prop} {f : V → Q} (ports : SeseInterface E f)
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩)
    (q : Q) (e : DirectedEdge E) (first : f e.val.1 = q) (second : f e.val.2 = q) :
    f (fiberEdgeLabel ports inner q e first second).2 = q :=
  ((inner q).label (internalEdge f q e first second)).2.property

theorem fiber_edge_label_avoids {E : V → V → Prop} {f : V → Q} (ports : SeseInterface E f)
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩)
    (q : Q) (e : DirectedEdge E) (first : f e.val.1 = q) (second : f e.val.2 = q) :
    (fiberEdgeLabel ports inner q e first second).2 ≠ ports.entry q :=
  fun same => (inner q).avoidsRoot _ (Subtype.ext same)

theorem fiber_edge_label_injective {E : V → V → Prop} {f : V → Q} (ports : SeseInterface E f)
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩)
    (q : Q) (e d : DirectedEdge E) (first : f e.val.1 = q) (second : f e.val.2 = q)
    (third : f d.val.1 = q) (fourth : f d.val.2 = q)
    (same : fiberEdgeLabel ports inner q e first second = fiberEdgeLabel ports inner q d third fourth) : e = d := by
  have labels : (inner q).label (internalEdge f q e first second) =
      (inner q).label (internalEdge f q d third fourth) :=
    Prod.ext (congrArg (fun value : Bool × V => value.1) same)
      (Subtype.ext (congrArg Prod.snd same))
  have sameEdges := (inner q).injective _ _ labels
  exact Subtype.ext (congrArg (fun edge => (edge.val.1.val, edge.val.2.val)) sameEdges)

theorem fiber_edge_label_transfer {E : V → V → Prop} {f : V → Q} (ports : SeseInterface E f)
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩)
    {q t : Q} (same : q = t) (e : DirectedEdge E)
    (first : f e.val.1 = q) (second : f e.val.2 = q)
    (third : f e.val.1 = t) (fourth : f e.val.2 = t) :
    fiberEdgeLabel ports inner q e first second = fiberEdgeLabel ports inner t e third fourth := by
  cases same
  rfl

noncomputable def assembledEdgeSlots {E : V → V → Prop} {f : V → Q} {h : V}
    (ports : SeseInterface E f) (root : ports.entry (f h) = h)
    (spine : EdgeSlots (quotientRelation E f) (f h))
    (inner : ∀ q, EdgeSlots (inducedRelation E (fun x => f x = q)) ⟨ports.entry q, ports.entryFiber q⟩) :
    EdgeSlots E h := by
  classical
  let outerLabel : ∀ e : DirectedEdge E, f e.val.1 ≠ f e.val.2 → Bool × V :=
    fun e different => let value := spine.label (externalEdge f e different)
      (value.1, ports.entry value.2)
  have outerFiber : ∀ e different, f (outerLabel e different).2 =
      (spine.label (externalEdge f e different)).2 := fun _ _ => ports.entryFiber _
  let label : DirectedEdge E → Bool × V := fun e =>
    if different : f e.val.1 ≠ f e.val.2 then outerLabel e different
    else fiberEdgeLabel ports inner (f e.val.1) e rfl (Classical.not_not.mp different).symm
  refine ⟨label, ?_, ?_⟩
  · intro e
    by_cases crossing : f e.val.1 ≠ f e.val.2
    · simp only [label, dif_pos crossing]
      intro same
      exact spine.avoidsRoot _ ((outerFiber e crossing).symm.trans (congrArg f same))
    · simp only [label, dif_neg crossing]
      intro same
      have fiber := fiber_edge_label_fiber ports inner (f e.val.1) e rfl (Classical.not_not.mp crossing).symm
      have rootFiber : f e.val.1 = f h := fiber.symm.trans (congrArg f same)
      exact fiber_edge_label_avoids ports inner (f e.val.1) e rfl (Classical.not_not.mp crossing).symm
        (same.trans (root.symm.trans (congrArg ports.entry rootFiber.symm)))
  · intro e d same
    by_cases first : f e.val.1 ≠ f e.val.2 <;> by_cases second : f d.val.1 ≠ f d.val.2
    · simp only [label, dif_pos first, dif_pos second] at same
      have targets := congrArg Prod.snd same
      have slotsSame : spine.label (externalEdge f e first) = spine.label (externalEdge f d second) :=
        Prod.ext (congrArg (fun value : Bool × V => value.1) same)
          ((outerFiber e first).symm.trans ((congrArg f targets).trans (outerFiber d second)))
      have quotientsSame := spine.injective _ _ slotsSame
      have sources := congrArg (fun edge => edge.val.1) quotientsSame
      have ends := congrArg (fun edge => edge.val.2) quotientsSame
      exact Subtype.ext (Prod.ext
        ((ports.exits _ _ first e.property).trans
          ((congrArg ports.exit sources).trans (ports.exits _ _ second d.property).symm))
        ((ports.enters _ _ first e.property).trans
          ((congrArg ports.entry ends).trans (ports.enters _ _ second d.property).symm)))
    · simp only [label, dif_pos first, dif_neg second] at same
      have targetSame := congrArg Prod.snd same
      have fiber := fiber_edge_label_fiber ports inner (f d.val.1) d rfl (Classical.not_not.mp second).symm
      have qSame := (outerFiber e first).symm.trans ((congrArg f targetSame).trans fiber)
      exact False.elim (fiber_edge_label_avoids ports inner (f d.val.1) d rfl
        (Classical.not_not.mp second).symm
        (targetSame.symm.trans (congrArg ports.entry qSame)))
    · simp only [label, dif_neg first, dif_pos second] at same
      have targetSame := congrArg Prod.snd same
      have fiber := fiber_edge_label_fiber ports inner (f e.val.1) e rfl (Classical.not_not.mp first).symm
      have qSame := (outerFiber d second).symm.trans ((congrArg f targetSame.symm).trans fiber)
      exact False.elim (fiber_edge_label_avoids ports inner (f e.val.1) e rfl
        (Classical.not_not.mp first).symm
        (targetSame.trans (congrArg ports.entry qSame)))
    · simp only [label, dif_neg first, dif_neg second] at same
      have qSame : f e.val.1 = f d.val.1 :=
        (fiber_edge_label_fiber ports inner (f e.val.1) e rfl (Classical.not_not.mp first).symm).symm.trans
          ((congrArg f (congrArg Prod.snd same)).trans
            (fiber_edge_label_fiber ports inner (f d.val.1) d rfl (Classical.not_not.mp second).symm))
      have labelSame : fiberEdgeLabel ports inner (f e.val.1) e rfl (Classical.not_not.mp first).symm =
          fiberEdgeLabel ports inner (f e.val.1) d qSame.symm
            ((Classical.not_not.mp second).symm.trans qSame.symm) := by
        exact same.trans (fiber_edge_label_transfer ports inner qSame.symm d rfl
          (Classical.not_not.mp second).symm qSame.symm
          ((Classical.not_not.mp second).symm.trans qSame.symm))
      exact fiber_edge_label_injective ports inner _ e d _ _ _ _ labelSame

end ReducibleFlow.Formal

