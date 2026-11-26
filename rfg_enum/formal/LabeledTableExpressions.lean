module
public import CachedArithmeticExpressions
public import RootedLabeledTableFormula
public import MarkedReachableAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

inductive LabeledTableAddress where
  | binomial : Nat → Nat → LabeledTableAddress
  | dyadic : Nat → LabeledTableAddress
  | strong : Nat → LabeledTableAddress
  | blocks : Nat → Nat → LabeledTableAddress
  | acyclic : Nat → Nat → LabeledTableAddress
  | reachable : Nat → Nat → Nat → LabeledTableAddress
  | marked : Nat → Nat → Nat → LabeledTableAddress
  | markedReachable : Nat → Nat → Nat → Nat → LabeledTableAddress
  | source : Nat → LabeledTableAddress
  | rooted : Nat → LabeledTableAddress
  deriving DecidableEq

noncomputable def labeledTableValue : LabeledTableAddress → Int
  | .binomial n k => Binomial n k
  | .dyadic exponent => (2 ^ exponent : Nat)
  | .strong n => StrongRootNumber n
  | .blocks n k => RegionBlockNumber n k
  | .acyclic n k => RegionAcyclicAssemblyNumber n k
  | .reachable a n k => RegionReachablePoolAssemblyNumber a n k
  | .marked unmarked marked k => markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k
  | .markedReachable a unmarked marked k => MarkedReachableAssemblyNumber a unmarked marked k
  | .source 0 => 0
  | .source (n + 1) => simpleLabeledCount (finListing (n + 1)) (RootedSource ⟨0, Nat.zero_lt_succ n⟩)
  | .rooted 0 => 0
  | .rooted (n + 1) => simpleLabeledCount (finListing (n + 1)) (RootedReducible ⟨0, Nat.zero_lt_succ n⟩)

abbrev LabeledTableExpr := CachedIntExpr LabeledTableAddress

def labeledStrongExpression : Nat → LabeledTableExpr
  | 0 => .literal 0
  | 1 => .literal 1
  | n + 2 => cachedPrefixSum (n + 2) (fun m =>
      .mul (.mul (.read (.binomial (n + 1) m)) (.read (.dyadic (n + 1 - m))))
        (cachedPrefixSum (n + 2) (fun k => .read (.markedReachable 1 (n + 1 - m) m k))))

def labeledBlockExpression : Nat → Nat → LabeledTableExpr
  | 0, k => .literal (if k = 0 then 1 else 0)
  | _n + 1, 0 => .literal 0
  | n + 1, k + 1 => cachedPrefixSum (n + 1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i + 1))) (.read (.strong (i + 1))))
        (.read (.blocks (n - i) k)))

def labeledAcyclicExpression (n k : Nat) : LabeledTableExpr :=
  if k = 0 then .literal (if n = 0 then 1 else 0) else
  if k ≤ n then cachedPrefixSum k (fun j => .mul (.literal (AlternatingSign (j + 2)))
    (cachedPrefixSum (n - k + 1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n (j + 1 + i))) (.read (.blocks (j + 1 + i) (j + 1))))
        (.read (.dyadic ((j + 1 + i) * (k - (j + 1))))))
        (.read (.acyclic (n - (j + 1 + i)) (k - (j + 1))))))) else .literal 0

def labeledReachableExpression (a n k : Nat) : LabeledTableExpr :=
  if k = 0 then .literal (if n = 0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a * k))) (.read (.acyclic n k)))
      (cachedPrefixSum k (fun m => cachedPrefixSum (n + 1) (fun s =>
        .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m)))
          (.read (.dyadic ((n - s) * m)))) (.read (.acyclic (n - s) (k - m))))))

def labeledMarkedExpression (unmarked marked k : Nat) : LabeledTableExpr :=
  cachedPrefixSum (k + 1) (fun m =>
    .mul (.mul (.mul (.literal (AlternatingSign m)) (.read (.acyclic unmarked (k - m))))
      (.read (.blocks marked m))) (.read (.dyadic (unmarked * m))))

def labeledMarkedReachableExpression (a unmarked marked k : Nat) : LabeledTableExpr :=
  if k = 0 then .literal (if unmarked = 0 ∧ marked = 0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a * k))) (.read (.marked unmarked marked k)))
      (cachedPrefixSum k (fun m => cachedPrefixSum (unmarked + 1) (fun i => cachedPrefixSum (marked + 1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial unmarked i)) (.read (.binomial marked j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((unmarked - i) * m))))
          (.read (.marked (unmarked - i) (marked - j) (k - m)))))))

def labeledSourceExpression : Nat → LabeledTableExpr
  | 0 => .literal 0
  | n + 1 => cachedPrefixSum (n + 1) (fun k => .read (.reachable 1 n k))

def labeledRootedExpression : Nat → LabeledTableExpr
  | 0 => .literal 0
  | n + 1 => .mul (.read (.dyadic n)) (.read (.source (n + 1)))

def labeledTableExpression : LabeledTableAddress → LabeledTableExpr
  | .binomial 0 k => .literal (if k = 0 then 1 else 0)
  | .binomial (_n + 1) 0 => .literal 1
  | .binomial (n + 1) (k + 1) => .add (.read (.binomial n k)) (.read (.binomial n (k + 1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n + 1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => labeledStrongExpression n
  | .blocks n k => labeledBlockExpression n k
  | .acyclic n k => labeledAcyclicExpression n k
  | .reachable a n k => labeledReachableExpression a n k
  | .marked unmarked marked k => labeledMarkedExpression unmarked marked k
  | .markedReachable a unmarked marked k => labeledMarkedReachableExpression a unmarked marked k
  | .source n => labeledSourceExpression n
  | .rooted n => labeledRootedExpression n

end ReducibleFlow.Formal

