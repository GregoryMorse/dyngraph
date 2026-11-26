module
public import ProjectionCost

@[expose] public section

/-! S02.interfaces / LEX:prop:proj. The three actual projection passes
under a fixed-field record-machine model. Input subtrees are shared
references; output nodes contain only labels, intervals and child links.
No member enumeration, dictionary call or arbitrary payload callback is
assigned unit cost. The local expressions count reads, control/calls,
bounded scalar operations and fixed-size record construction. -/
namespace DynamicLexBFS.PaperProjectionMachine
open History SpanAnnotation GenericForest
variable {α : Type}

def fields (n : Nat) := n
def record (n : Nat) := n+1
def annCell := fields 1+1+record 3+record 2+1
def annDone := annCell+1
def annFork := fields 3+1+fields 2+2+fields 2+3+record 5+record 2+1
def collectEmpty := fields 5+3+record 3+1
def collectDone := fields 7+3+record 3+record 5+record 3+1
def collectPop := fields 10+4+1+record 3+record 5+2+record 3+1
def collectFork := fields 8+4+2+fields 3+4+record 3+1
def rootLeaf := fields 6+3+record 3+record 5+record 3+1
def rootFork := fields 8+4+1+record 3+record 5+2+record 3+1
def eraseEmpty := fields 1+1+record 3+1
def eraseNode := fields 6+1+2+record 5+4+record 3+1

theorem local_bounds : annCell ≤ 64 ∧ annDone ≤ 64 ∧ annFork ≤ 64 ∧
    collectEmpty ≤ 64 ∧ collectDone ≤ 64 ∧ collectPop ≤ 64 ∧ collectFork ≤ 64 ∧
    rootLeaf ≤ 64 ∧ rootFork ≤ 64 ∧ eraseEmpty ≤ 64 ∧ eraseNode ≤ 64 := by decide

def annotate : Tree α → Nat → SpanAnnotation.Result α × Nat
  | whole@(.cell _), start => (⟨.leaf whole start start,1⟩,annCell)
  | whole@(.done _ _), start => (⟨.leaf whole start (start+1),1⟩,annDone)
  | whole@(.branch _ _ _ left right), start =>
      let l := annotate left start
      let r := annotate right (upper l.1.tree)
      (⟨.fork whole start (upper r.1.tree) l.1.tree r.1.tree,1+l.1.visits+r.1.visits⟩,
        l.2+r.2+annFork)

theorem annotate_correct (h : Tree α) (start : Nat) :
    (annotate h start).1 = SpanAnnotation.annotate h start ∧
      (annotate h start).2 ≤ 64*Size.nodes h := by
  induction h generalizing start with
  | cell C => exact ⟨rfl,local_bounds.1⟩
  | done v t => exact ⟨rfl,local_bounds.2.1⟩
  | branch k t cache left right ihl ihr =>
    have hl := ihl start
    have hr := ihr (upper (SpanAnnotation.annotate left start).tree)
    refine ⟨?_,?_⟩
    · simp only [annotate,hl.1,hr.1,SpanAnnotation.annotate]
    · simp only [annotate,hl.1,Size.nodes]
      have hlocal := local_bounds.2.2.1
      omega

def collect : SpanTree α → SpanForest.MarkForest α → SpanForest.Result α × Nat
  | .leaf h lo hi, tail => match h with
    | .done v t => (⟨.node ⟨v,t,h⟩ lo hi .empty tail,1,1⟩,collectDone)
    | _ => (⟨tail,1,0⟩,collectEmpty)
  | .fork h lo hi left right, tail => match h with
    | .branch (.pop v) t _ _ _ =>
      let children := collect right .empty
      (⟨.node ⟨v,t,h⟩ lo hi children.1.forest tail,1+children.1.visits,1+children.1.emitted⟩,
        children.2+collectPop)
    | _ =>
      let r := collect right tail
      let l := collect left r.1.forest
      (⟨l.1.forest,1+r.1.visits+l.1.visits,r.1.emitted+l.1.emitted⟩,r.2+l.2+collectFork)

theorem collect_correct (h : Tree α) (start : Nat) (ann : SpanTree α)
    (hd : Decorates h start ann) (tail : SpanForest.MarkForest α) :
    (collect ann tail).1 = SpanForest.collect ann tail ∧ (collect ann tail).2 ≤ 64*Size.nodes h := by
  induction hd generalizing tail with
  | cell => exact ⟨rfl,local_bounds.2.2.2.1⟩
  | done => exact ⟨rfl,local_bounds.2.2.2.2.1⟩
  | @branch left lo l right r k t cache hl hr ihl ihr =>
    cases k with
    | root =>
      have hright := ihr tail
      have hleft := ihl (SpanForest.collect r tail).forest
      refine ⟨?_,?_⟩
      · simp only [collect,hright.1,hleft.1,SpanForest.collect]
      · simp only [collect,hright.1,Size.nodes]
        have hlocal : collectFork ≤ 64 := by decide
        omega
    | hit v =>
      have hright := ihr tail
      have hleft := ihl (SpanForest.collect r tail).forest
      refine ⟨?_,?_⟩
      · simp only [collect,hright.1,hleft.1,SpanForest.collect]
      · simp only [collect,hright.1,Size.nodes]
        have hlocal : collectFork ≤ 64 := by decide
        omega
    | pop v =>
      have hright := ihr .empty
      refine ⟨?_,?_⟩
      · simp only [collect,hright.1,SpanForest.collect]
      · simp only [collect,Size.nodes]
        have hlocal : collectPop ≤ 64 := by decide
        omega

def root (r : α) : SpanTree α → SpanForest.Result α × Nat
  | .leaf h lo hi => match h with
    | .done _ _ => (⟨.node ⟨r,1,h⟩ lo hi .empty .empty,1,1⟩,rootLeaf)
    | _ => (⟨.empty,1,0⟩,rootLeaf)
  | .fork h lo hi _ right => match h with
    | .branch .root _ _ _ _ =>
      let children := collect right .empty
      (⟨.node ⟨r,1,h⟩ lo hi children.1.forest .empty,1+children.1.visits,1+children.1.emitted⟩,
        children.2+rootFork)
    | _ => (⟨.empty,1,0⟩,rootLeaf)

theorem root_correct (r : α) (h : Tree α) (start : Nat) (ann : SpanTree α)
    (hd : Decorates h start ann) :
    (root r ann).1 = RootProgram.run r ann ∧ (root r ann).2 ≤ 64*Size.nodes h := by
  cases hd with
  | cell => exact ⟨rfl,by change rootLeaf ≤ 64; decide⟩
  | done => exact ⟨rfl,by change rootLeaf ≤ 64; decide⟩
  | @branch left lo l right rr k t cache hl hr =>
    cases k with
    | root =>
      have hc := collect_correct right (upper l) rr hr .empty
      refine ⟨?_,?_⟩
      · simp only [root,hc.1,RootProgram.run]
      · simp only [root,Size.nodes]
        have hlocal : rootFork ≤ 64 := by decide
        omega
    | hit v =>
      refine ⟨rfl,?_⟩
      have hh : rootLeaf ≤ 64 := by decide
      change rootLeaf ≤ 64*(1+Size.nodes left+Size.nodes right)
      omega
    | pop v =>
      refine ⟨rfl,?_⟩
      have hh : rootLeaf ≤ 64 := by decide
      change rootLeaf ≤ 64*(1+Size.nodes left+Size.nodes right)
      omega

def erase : SpanForest.MarkForest α → GenericForest.MapResult α × Nat
  | .empty => (⟨.empty,1,0⟩,eraseEmpty)
  | .node mark lo hi children siblings =>
    let c := erase children
    let s := erase siblings
    (⟨.node mark.vertex lo hi c.1.forest s.1.forest,1+c.1.visits+s.1.visits,1+c.1.emitted+s.1.emitted⟩,
      c.2+s.2+eraseNode)

theorem erase_correct (forest : SpanForest.MarkForest α) :
    (erase forest).1 = GenericForest.mapProgram SliceMarks.Mark.vertex forest ∧
      (erase forest).2 ≤ 64*(GenericForest.mapProgram SliceMarks.Mark.vertex forest).visits := by
  induction forest with
  | empty => exact ⟨rfl,by change eraseEmpty ≤ 64; decide⟩
  | node mark lo hi children siblings ihc ihs =>
    refine ⟨?_,?_⟩
    · simp only [erase,ihc.1,ihs.1,GenericForest.mapProgram]
    · simp only [erase,GenericForest.mapProgram]
      have hlocal : eraseNode ≤ 64 := by decide
      omega

structure Result (α : Type) where
  forest : Forest α
  words : Nat

def project (r : α) (h : Tree α) : Result α :=
  let ann := annotate h 0
  let selected := root r ann.1.tree
  let out := erase selected.1.forest
  ⟨out.1.forest,ann.2+selected.2+out.2+64⟩

theorem project_same (r : α) (h : Tree α) : (project r h).forest = ProjectionProgram.project r h := by
  have ha := (annotate_correct h 0).1
  have hr := (root_correct r h 0 (SpanAnnotation.annotate h 0).tree (SpanAnnotation.annotate_correct h 0)).1
  have he := (erase_correct (RootProgram.run r (SpanAnnotation.annotate h 0).tree).forest).1
  simp only [project,ha,hr,he,ProjectionProgram.project,ProjectionProgram.run]

theorem project_words (r : α) (h : Tree α) (hf : RootForm.Form r h) (hv : PopValidity.Valid h) :
    (project r h).words ≤ 256*Size.nodes h+128 := by
  have ha := annotate_correct h 0
  have hr := root_correct r h 0 (SpanAnnotation.annotate h 0).tree (SpanAnnotation.annotate_correct h 0)
  have he := erase_correct (RootProgram.run r (SpanAnnotation.annotate h 0).tree).forest
  have hs := RootProgram.correct r (SpanAnnotation.annotate_correct h 0) hf hv
  have hm := (GenericForest.mapProgram_counts SliceMarks.Mark.vertex (RootProgram.run r (SpanAnnotation.annotate h 0).tree).forest).1
  have hn : GenericForest.nodes (RootProgram.run r (SpanAnnotation.annotate h 0).tree).forest ≤ Size.nodes h := by
    have ht := hs.2.2.2.1
    have he := hs.2.2.2.2.1
    have hn := hs.2.2.2.2.2
    omega
  simp only [project,ha.1,hr.1]
  omega

end DynamicLexBFS.PaperProjectionMachine
