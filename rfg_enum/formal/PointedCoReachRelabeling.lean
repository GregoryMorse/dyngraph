module
public import PointedCoReachLayerCounting
public import PoolHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {V : Type u} {W : Type v} {C : Type w} {D : Type z} {P : Type p}

theorem transport_pointed_header_reach_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (graph : ReachablePoolHeaderGraph P first) (head : C) :
    Reach (headerCondensation second (transportReachablePoolHeaderGraph tails heads first second owners graph).val.fst.val)
      (heads.forward head) secondExit ↔ Reach (headerCondensation first graph.val.fst.val) head firstExit := by
  change Reach (headerCondensation second (relabeledHeaderEdges tails heads graph.val.fst.val))
    (heads.forward head) secondExit ↔ _
  rw [relabeled_header_condensation tails heads first second owners, ← exits]
  exact (iso_reach_iff (transportedRelationIso heads (headerCondensation first graph.val.fst.val))).symm

def transportCoReachPointedPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (graph : CoReachPointedPoolHeaderGraph P first firstExit) : CoReachPointedPoolHeaderGraph P second secondExit :=
  ⟨transportReachablePoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have path := (transport_pointed_header_reach_iff tails heads first second owners firstExit secondExit exits
      graph.val (heads.backward head)).mpr (graph.property _)
    rw [heads.right_inverse] at path
    exact path⟩

def transportExactCoReachPointedPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactCoReachPointedPoolHeaderGraph P first firstExit leftMarks) :
    ExactCoReachPointedPoolHeaderGraph P second secondExit rightMarks :=
  ⟨transportReachablePoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have path := (transport_pointed_header_reach_iff tails heads first second owners firstExit secondExit exits
      graph.val (heads.backward head)).trans ((graph.property _).trans (marks (heads.backward head)).symm)
    rw [heads.right_inverse] at path
    exact path⟩

theorem transport_co_reach_pointed_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (graph : CoReachPointedPoolHeaderGraph P first firstExit) :
    transportCoReachPointedPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits)
      (transportCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits graph) = graph := by
  apply Subtype.ext
  exact transport_reachable_pool_header_graph_roundtrip tails heads first second owners graph.val

theorem transport_exact_co_reach_pointed_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactCoReachPointedPoolHeaderGraph P first firstExit leftMarks) :
    transportExactCoReachPointedPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportExactCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits
        leftMarks rightMarks marks graph) = graph := by
  apply Subtype.ext
  exact transport_reachable_pool_header_graph_roundtrip tails heads first second owners graph.val

theorem co_reach_pointed_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit) :
    finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools sourceTails sourceHeads first firstExit⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools targetTails targetHeads second secondExit⟩ := by
  exact cardinality_bijection _ _
    (transportCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits)
    (transportCoReachPointedPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits))
    (transport_co_reach_pointed_pool_graph_roundtrip tails heads first second owners firstExit secondExit exits)
    (transport_co_reach_pointed_pool_graph_roundtrip tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits))

theorem exact_co_reach_pointed_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstExit : C) (secondExit : D) (exits : heads.forward firstExit = secondExit)
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools sourceTails sourceHeads first firstExit leftMarks⟩ =
      finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools targetTails targetHeads second secondExit rightMarks⟩ := by
  exact cardinality_bijection _ _
    (transportExactCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits leftMarks rightMarks marks)
    (transportExactCoReachPointedPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks))
    (transport_exact_co_reach_pointed_pool_graph_roundtrip tails heads first second owners firstExit secondExit exits leftMarks rightMarks marks)
    (transport_exact_co_reach_pointed_pool_graph_roundtrip tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks))

end ReducibleFlow.Formal

