module
public import CountingModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- Arithmetic syntax for the displayed table recurrences. Prefix sums are
expanded into binary additions, so their arithmetic cost is not hidden. -/
def programSum : List (CachedIntExpr A) → CachedIntExpr A
  | [] => .literal 0
  | first::rest => .add first (programSum rest)
def programPrefix (n : Nat) (term : Nat → CachedIntExpr A) : CachedIntExpr A :=
  programSum ((List.finRange n).map (fun i => term i.val))
abbrev ProgramExpr := CachedIntExpr LabeledTableAddress

/-- One explicit arithmetic expression for each kind of table cell. -/
def programStrong (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun previous => Nat.casesOn previous (.literal 1) (fun n =>
    programPrefix (n+2) (fun m =>
      .mul (.mul (.read (.binomial (n+1) m)) (.read (.dyadic (n+1-m))))
        (programPrefix (n+2) (fun k => .read (.markedReachable 1 (n+1-m) m k))))))
def programBlock (size blocks : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal (if blocks=0 then 1 else 0)) (fun n =>
    Nat.casesOn blocks (.literal 0) (fun k => programPrefix (n+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i+1))) (.read (.strong (i+1))))
        (.read (.blocks (n-i) k)))))
def programDag (n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
  if k≤n then programPrefix k (fun j => .mul (.literal ((-1 : Int)^(j+2)))
    (programPrefix (n-k+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n (j+1+i))) (.read (.blocks (j+1+i) (j+1))))
        (.read (.dyadic ((j+1+i)*(k-(j+1))))))
        (.read (.acyclic (n-(j+1+i)) (k-(j+1))))))) else .literal 0
def programReach (a n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.acyclic n k)))
      (programPrefix k (fun m => programPrefix (n+1) (fun s =>
        .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m)))
          (.read (.dyadic ((n-s)*m)))) (.read (.acyclic (n-s) (k-m))))))
def programMarked (u v k : Nat) : ProgramExpr :=
  programPrefix (k+1) (fun m =>
    .mul (.mul (.mul (.literal ((-1 : Int)^m)) (.read (.acyclic u (k-m))))
      (.read (.blocks v m))) (.read (.dyadic (u*m))))
def programMarkedReach (a u v k : Nat) : ProgramExpr :=
  if k=0 then .literal (if u=0 ∧ v=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.marked u v k)))
      (programPrefix k (fun m => programPrefix (u+1) (fun i => programPrefix (v+1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial u i)) (.read (.binomial v j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((u-i)*m))))
          (.read (.marked (u-i) (v-j) (k-m)))))))
def programSource (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => programPrefix (n+1) (fun k => .read (.reachable 1 n k)))
def programRooted (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => .mul (.read (.dyadic n)) (.read (.source (n+1))))
def programExpression : LabeledTableAddress → ProgramExpr
  | .binomial 0 k => .literal (if k=0 then 1 else 0)
  | .binomial (_+1) 0 => .literal 1
  | .binomial (n+1) (k+1) => .add (.read (.binomial n k)) (.read (.binomial n (k+1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n+1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => programStrong n
  | .blocks n k => programBlock n k
  | .acyclic n k => programDag n k
  | .reachable a n k => programReach a n k
  | .marked u v k => programMarked u v k
  | .markedReachable a u v k => programMarkedReach a u v k
  | .source n => programSource n
  | .rooted n => programRooted n

/-- The finite domain and mass/stage order used by the uniform evaluator. -/
def programWithin (N : Nat) : LabeledTableAddress → Prop
  | .binomial n k | .blocks n k | .acyclic n k => n≤N ∧ k≤N
  | .dyadic e => e≤N*N
  | .strong n | .source n | .rooted n => n≤N
  | .reachable a n k => a≤N ∧ n≤N ∧ k≤N
  | .marked u v k => u+v≤N ∧ k≤N
  | .markedReachable a u v k => a≤N ∧ u+v≤N ∧ k≤N
instance programWithinDecidable (N : Nat) (address : LabeledTableAddress) :
    Decidable (programWithin N address) := by
  cases address <;> unfold programWithin <;> infer_instance
def programMainRank (N mass stage index : Nat) : Nat :=
  N*N+1+(N+1)*(N+1)+(mass*8+stage)*(N+1)+index
def programRank (N : Nat) : LabeledTableAddress → Nat
  | .binomial n k => N*N+1+n*(N+1)+k
  | .dyadic e => e
  | .strong n => programMainRank N n 0 0
  | .blocks n k => programMainRank N n 1 k
  | .acyclic n k => programMainRank N n 2 k
  | .marked u v k => programMainRank N (u+v) 3 k
  | .reachable _ n k => programMainRank N n 4 k
  | .markedReachable _ u v k => programMainRank N (u+v) 5 k
  | .source n => programMainRank N n 6 0
  | .rooted n => programMainRank N n 7 0
def programProduct (first : List A) (second : List B) : List (A×B) :=
  first.flatMap (fun a => second.map (fun b => (a,b)))
def programRawCells (N : Nat) : List LabeledTableAddress :=
  let points := List.range (N+1)
  let pairs := programProduct points points
  let triples := programProduct points pairs
  let quadruples := programProduct points triples
  ((List.range (N*N+1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++ points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++ pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted
def programCells (N : Nat) : List LabeledTableAddress :=
  (programRawCells N |>.filter (fun a => decide (programWithin N a))).mergeSort
    (fun a b => decide (programRank N a≤programRank N b))
/-- Literal sequential execution, starting with zero and storing every cell once. -/
def programAddressKey : LabeledTableAddress → Nat×List Nat
  | .binomial n k => (0,[n,k])
  | .dyadic e => (1,[e])
  | .strong n => (2,[n])
  | .blocks n k => (3,[n,k])
  | .acyclic n k => (4,[n,k])
  | .reachable a n k => (5,[a,n,k])
  | .marked u v k => (6,[u,v,k])
  | .markedReachable a u v k => (7,[a,u,v,k])
  | .source n => (8,[n])
  | .rooted n => (9,[n])
def programStore (values : LabeledTableAddress → Int) (target : LabeledTableAddress) (value : Int) :=
  fun address => if programAddressKey address=programAddressKey target then value else values address
def programRun : List LabeledTableAddress → (LabeledTableAddress → Int) → (LabeledTableAddress → Int)
  | [],values => values
  | target::rest,values => programRun rest (programStore values target ((programExpression target).eval values))
def programCache (N : Nat) := programRun (programCells N) (fun _ => 0)
def programmedReach (a n k : Nat) : Nat :=
  (programCache (a+n+k+1) (.reachable a n k)).toNat
def programOperations (N : Nat) : Nat :=
  ((programCells N).map (fun a => (programExpression a).operations)).sum
def programOperandValues {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) : List Int :=
  expression.recOn (fun value => [value]) (fun address => [values address])
    (fun first second left right => (first.eval values+second.eval values)::(left++right))
    (fun first second left right => (first.eval values-second.eval values)::(left++right))
    (fun first second left right => (first.eval values*second.eval values)::(left++right))
def programIntermediates : List LabeledTableAddress → (LabeledTableAddress → Int) → List Int
  | [],_ => []
  | target::rest,values => programOperandValues values (programExpression target) ++
      programIntermediates rest (programStore values target ((programExpression target).eval values))
def programBits (N : Nat) := 60*(N+1)*(N+1)+2
/-- Charge each arithmetic tree node, read, literal and store at the uniform
word cost 8 M(bits). This also bounds the value-sensitive bit-cost model. -/
def programBitCharge (M : Nat → Nat) (N : Nat) :=
  (2*programOperations N+2*(programCells N).length)*8*M (programBits N)
structure ProgramSpecification : Prop where
  strong : ∀ N n, 0<N → n≤N → programCache N (.strong n)=(strongRoot n : Int)
  source : ∀ N n, n+1≤N → programCache N (.source (n+1))=(source (n+1) 0 : Int)
  rooted : ∀ N n, n+1≤N → programCache N (.rooted (n+1))=(rooted (n+1) 0 : Int)
  arithmetic : ∀ N, programOperations N≤100*(N+1)^7
  operands : ∀ N, 0<N → ∀ value, value∈programIntermediates (programCells N) (fun _ => 0) →
    value.natAbs<2^(programBits N-1)
  bits : ∀ N, programBits N≤62*(N+1)^2
  bitCost : ∀ M growth, (∀ bits, 0<bits → bits≤M bits) → Monotone M →
    (∀ bits, 0<bits → M (248*bits)≤growth*M bits) → ∀ N, 0<N →
      programBitCharge M N≤(225280*growth)*(N^7*M (N*N))

end ReducibleFlow.Statement
