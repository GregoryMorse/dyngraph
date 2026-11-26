module
public import PaperWholeSpaceResumeCore

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. One arc edit changes the graph
size by at most one on the SAME registered universe. Derive the old/new
comparison, then normalize the actual cut/correct/resume envelope to the
edited graph. No graph-size or space comparison is supplied as a contract. -/
namespace DynamicLexBFS.PaperWholeSpaceGraphBounds
open History Completion CertificateHeap IndexedCost

theorem one_row (f g : Nat → Nat) (pivot : Nat) (V : List Nat) (unique : V.Nodup)
    (same : ∀ v,v≠pivot → f v=g v) (changed : f pivot≤g pivot+1) :
    Size.weight f V≤Size.weight g V+1 := by
  induction V with
  | nil => change 0≤0+1;omega
  | cons v rest ih =>
    have nodup:=List.nodup_cons.mp unique
    by_cases head : v=pivot
    · subst v
      have tail : Size.weight f rest=Size.weight g rest:=by
        unfold Size.weight
        congr 1
        apply List.map_congr_left
        intro u member
        exact same u (fun equal => nodup.1 (equal ▸ member))
      simp only [Size.weight,List.map_cons,List.sum_cons]
      change f pivot+Size.weight f rest≤g pivot+Size.weight g rest+1
      rw [tail]
      omega
    · have first:=same v head
      have tail:=ih nodup.2
      simp only [Size.weight,List.map_cons,List.sum_cons]
      change f v+Size.weight f rest≤g v+Size.weight g rest+1
      omega

theorem pivot_degree (ins : Bool) (E : Nat → Nat → Bool) (pivot y : Nat) (V : List Nat) (unique : V.Nodup) :
    Size.degree E V pivot≤Size.degree (Dynamic.update ins E pivot y) V pivot+1 := by
  have selected : (V.filter (E pivot)).Nodup:=unique.filter _
  have sub : V.filter (E pivot)⊆V.filter (Dynamic.update ins E pivot y pivot)++[y]:=by
    intro v member
    obtain ⟨inV,edge⟩:=List.mem_filter.mp member
    by_cases head : v=y
    · exact List.mem_append_right _ (List.mem_singleton.mpr head)
    · apply List.mem_append_left
      apply List.mem_filter.mpr
      exact ⟨inV,by simpa only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right head] using edge⟩
  have count:=selected.length_le_of_subset sub
  simpa only [Size.degree,List.length_append,List.length_singleton] using count

theorem old_arcs (ins : Bool) (E : Nat → Nat → Bool) (pivot y : Nat) (V : List Nat) (unique : V.Nodup) :
    Size.arcs E V≤Size.arcs (Dynamic.update ins E pivot y) V+1 := by
  apply one_row (Size.degree E V) (Size.degree (Dynamic.update ins E pivot y) V) pivot V unique
  · intro v different
    unfold Size.degree
    rw [Dynamic.unchanged_tail ins E pivot y v different]
  · exact pivot_degree ins E pivot y V unique

theorem old_graph (ins : Bool) (E : Nat → Nat → Bool) (pivot y : Nat) (V : List Nat) (unique : V.Nodup) :
    PaperTimeClausesModel.graphSize E V≤PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+1 := by
  have arcs:=old_arcs ins E pivot y V unique
  unfold PaperTimeClausesModel.graphSize
  omega

theorem edited_envelope (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre post : List Nat)
    (source : OrderCore.State Nat) (supported : StoredExecutable.Supported source.machine.base)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (support : PaperGraphSupport.Support (Dynamic.update ins E pivot y) V) :
    let cutoff:=(source.globalOrder.position pivot).getD 0
    let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
    ∀ point,point∈PaperWholeSpacePrepare.points source.machine.base source.machine.done cutoff supported input →
      point+PaperWholeSpaceCorrection.words source.machine.base source.machine.done cutoff supported input ins pivot y+
        PaperWholeSpaceResumeCall.allocated source supported ins pivot y r (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming)≤524288*(PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+1) := by
  have compared:=old_graph ins E pivot y V unique
  have actual:=PaperWholeSpaceResumeCore.cut_correct_resume ins E r pivot y V pre post source supported model
    root unique closed target keep changed graph graphModel support
  dsimp only at actual ⊢
  intro point member
  have first:=actual point member
  omega

end DynamicLexBFS.PaperWholeSpaceGraphBounds
