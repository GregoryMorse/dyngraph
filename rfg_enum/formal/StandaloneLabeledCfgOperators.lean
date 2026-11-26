module
public import OeisLabeledCfgExports

@[expose] public section

/-! Literal integer transitions of the public hand-written labeled CFG
program. Coefficients are computed directly; stored reads use its zero-default
maps. The three primary outputs retain the public capacity convolution. -/
namespace ReducibleFlow.Formal

abbrev StandaloneCfgValues := LabeledTableAddress → Int

def standaloneCfgContent (m : Nat) : LabeledTableExpr :=
  if m = 1 then .literal 1 else .mul (.literal m) (.read (.strong m))

def standaloneCfgBlockExpression (v k : Nat) : LabeledTableExpr :=
  cachedPrefixSum (v - k + 1) (fun i =>
    .mul (.mul (.literal (Binomial (v - 1) i)) (standaloneCfgContent (i + 1)))
      (.read (.blocks (v - (i + 1)) (k - 1))))

def standaloneCfgAcyclicExpression (v k : Nat) : LabeledTableExpr :=
  cachedPrefixSum k (fun j => cachedPrefixSum (v - (j + 1) + 1) (fun i =>
    .mul (.mul (.mul (.mul (.literal (AlternatingSign (j + 2)))
      (.literal (Binomial v (j + 1 + i)))) (.read (.blocks (j + 1 + i) (j + 1))))
      (.literal (2 ^ ((j + 1 + i) * (k - (j + 1))) : Nat)))
      (.read (.acyclic (v - (j + 1 + i)) (k - (j + 1))))))

def standaloneCfgMarkedExpression (vu vm blocks : Nat) : LabeledTableExpr :=
  cachedPrefixSum (blocks + 1) (fun ku =>
    .mul (.mul (.mul (.literal (AlternatingSign (blocks - ku)))
      (.read (.acyclic vu ku))) (.read (.blocks vm (blocks - ku))))
      (.literal (2 ^ (vu * (blocks - ku)) : Nat)))

def standaloneCfgReachableExpression (vu capacity blocks : Nat) : LabeledTableExpr :=
  if vu = 0 then .literal (if blocks = 0 then 1 else 0) else
  if blocks = 0 then .literal 0 else
    .sub (.mul (.read (.acyclic vu blocks)) (.literal (2 ^ (capacity * blocks) : Nat)))
      (cachedPrefixSum blocks (fun keptBlocks => cachedPrefixSum (vu + 1) (fun keptVertices =>
        .mul (.mul (.mul (.literal (Binomial vu keptVertices))
          (.read (.reachable capacity keptVertices keptBlocks)))
          (.read (.acyclic (vu - keptVertices) (blocks - keptBlocks))))
          (.literal (2 ^ ((vu - keptVertices) * keptBlocks) : Nat)))))

def standaloneCfgMarkedReachableExpression (vu vm blocks : Nat) : LabeledTableExpr :=
  if blocks = 0 then .literal (if vu = 0 ∧ vm = 0 then 1 else 0) else
    .sub (.mul (standaloneCfgMarkedExpression vu vm blocks) (.literal (2 ^ blocks : Nat)))
      (cachedPrefixSum blocks (fun keptBlocks => cachedPrefixSum (vu + 1) (fun keptUnmarked =>
        cachedPrefixSum (vm + 1) (fun keptMarked =>
          .mul (.mul (.mul (.mul (.literal (Binomial vu keptUnmarked))
            (.literal (Binomial vm keptMarked)))
            (.read (.markedReachable 1 keptUnmarked keptMarked keptBlocks)))
            (standaloneCfgMarkedExpression (vu - keptUnmarked) (vm - keptMarked) (blocks - keptBlocks)))
            (.literal (2 ^ ((vu - keptUnmarked) * keptBlocks) : Nat))))))

def standaloneCfgStrongExpression (v : Nat) : LabeledTableExpr :=
  cachedPrefixSum v (fun markedVertices =>
    .mul (.mul (.literal (Binomial (v - 1) markedVertices))
      (.literal (2 ^ (v - 1 - markedVertices) : Nat)))
      (cachedPrefixSum v (fun blocks =>
        .read (.markedReachable 1 (v - 1 - markedVertices) markedVertices blocks))))

def standaloneCfgSourceExpression (n : Nat) : LabeledTableExpr :=
  if n = 1 then .literal 1 else
    cachedPrefixSum n (fun blocks => .read (.reachable 1 (n - 1) blocks))

def standaloneCfgRootedExpression (n : Nat) : LabeledTableExpr :=
  cachedPrefixSum n (fun i =>
    .mul (.mul (.literal (Binomial (n - 1) i)) (.read (.strong (i + 1))))
      (cachedPrefixSum (n - (i + 1) + 1) (fun blocks =>
        .read (.reachable (i + 1) (n - (i + 1)) blocks))))

def standaloneCfgExpression : LabeledTableAddress → LabeledTableExpr
  | .strong v => standaloneCfgStrongExpression v
  | .blocks v k => standaloneCfgBlockExpression v k
  | .acyclic v k => standaloneCfgAcyclicExpression v k
  | .reachable capacity vu blocks => standaloneCfgReachableExpression vu capacity blocks
  | .markedReachable 1 vu vm blocks => standaloneCfgMarkedReachableExpression vu vm blocks
  | .source n => standaloneCfgSourceExpression n
  | .rooted n => standaloneCfgRootedExpression n
  | _ => .literal 0

def standaloneCfgInitial : StandaloneCfgValues
  | .strong 1 => 1
  | .blocks 0 0 => 1
  | .acyclic 0 0 => 1
  | .markedReachable 1 0 0 0 => 1
  | _ => 0

def standaloneCfgCoreRow (v : Nat) : List LabeledTableAddress :=
  (if v < 2 then [] else
    (List.range v).flatMap (fun marked => (List.range v).map (fun blocks =>
      .markedReachable 1 (v - 1 - marked) marked blocks)) ++ [.strong v]) ++
    (List.range v).flatMap (fun i => [.blocks v (i + 1), .acyclic v (i + 1)])

def standaloneCfgCoreCells (bound : Nat) : List LabeledTableAddress :=
  (List.range bound).flatMap (fun i => standaloneCfgCoreRow (i + 1))

def standaloneCfgOutputRow (n : Nat) : List LabeledTableAddress :=
  (List.range n).flatMap (fun i =>
    (List.range (n - (i + 1) + 1)).map (fun blocks =>
      .reachable (i + 1) (n - (i + 1)) blocks)) ++ [.source n, .rooted n]

def standaloneCfgOutputCells (bound : Nat) : List LabeledTableAddress :=
  (List.range bound).flatMap (fun i => standaloneCfgOutputRow (i + 1))

def standaloneCfgProgramState (bound : Nat) : StandaloneCfgValues :=
  executeCachedExpressions standaloneCfgExpression
    (standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) standaloneCfgInitial

def standaloneCfgPrimaryProgram (bound : Nat) : List Int × (List Int × List Int) :=
  let state := standaloneCfgProgramState bound
  ((List.range bound).map (fun i => state (.rooted (i + 1))),
    ((List.range bound).map (fun i => state (.source (i + 1))),
      (List.range bound).map (fun i => state (.strong (i + 1)))))

theorem standalone_cfg_prefix_as_range (n : Nat) (weight : Nat → Int) :
    IntPrefixSum n weight = ((List.range n).map weight).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [int_prefix_sum_succ, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ih]

theorem standalone_cfg_cached_range_sum (n : Nat) (term : Nat → LabeledTableExpr)
    (values : StandaloneCfgValues) :
    (cachedPrefixSum n term).eval values =
      ((List.range n).map (fun i => (term i).eval values)).sum :=
  (cached_prefix_sum_eval n term values).trans (standalone_cfg_prefix_as_range n _)

theorem standalone_cfg_zero_guard (selected rest other : Int) :
    (if selected = 0 ∨ rest = 0 then 0 else other * selected * rest) =
      other * selected * rest := by
  by_cases zero : selected = 0 ∨ rest = 0
  · rcases zero with zero | zero <;> simp [zero]
  · simp only [ite_eq_right zero]

theorem standalone_cfg_primary_empty : standaloneCfgPrimaryProgram 0 = ([], ([], [])) := rfl

end ReducibleFlow.Formal

