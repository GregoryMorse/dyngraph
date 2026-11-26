module
public import SelfcoreFamilyPackages
public import ScalarView

/-! Control for equation-carrying scalar operations. Carrier types remain
ordinary transparent definitions; only scalar operations are packaged. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open ReducibleFlow.Interface

structure ScalarLegendControl where
  parentWeight (parent : GammaNode) (childPeriod : Nat) :
    {value : Nat // value = if childPeriod % parent.fst = 0 then
      parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
      else 0}
  minor {n : Nat} (nodes : Fin (n+1) → GammaNode)
      (parents : List (Fin (n+1))) (row column : Fin n) :
    {value : Int // value = (parents.map (fun parent =>
      if parent.val = row.val+1 then 0 else
        (if column = row then (parentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
        (if column.val+1 = parent.val then
          (parentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum}

def nativeScalarLegendControl : ScalarLegendControl where
  parentWeight parent childPeriod := ⟨gammaParentWeight parent childPeriod, rfl⟩
  minor nodes parents row column := ⟨gammaMinor nodes parents row column, rfl⟩

theorem scalar_legend_control_unique (first second : ScalarLegendControl) : first = second := by
  cases first with
  | mk firstWeight firstMinor =>
    cases second with
    | mk secondWeight secondMinor =>
      have weights : firstWeight = secondWeight := by
        funext parent period
        exact Subtype.ext ((firstWeight parent period).property.trans
          (secondWeight parent period).property.symm)
      cases weights
      have minors : @firstMinor = @secondMinor := by
        funext n nodes parents row column
        exact Subtype.ext ((firstMinor nodes parents row column).property.trans
          (secondMinor nodes parents row column).property.symm)
      cases minors
      rfl

theorem scalar_legend_control_matrix (legend : ScalarLegendControl) {n : Nat}
    (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) :
    (legend.minor nodes parents row column).val = gammaMinor nodes parents row column := by
  cases scalar_legend_control_unique legend nativeScalarLegendControl
  rfl

theorem scalar_legend_control_exists : Nonempty ScalarLegendControl :=
  ⟨nativeScalarLegendControl⟩

def scalarLegendMapControl (legend : ScalarLegendControl) (parent : GammaNode) : List Nat :=
  (List.range 4).map (scalarValue legend.parentWeight parent)

theorem scalar_legend_control_projection (legend : ScalarLegendControl) (parent : GammaNode) (period : Nat) :
    scalarValue legend.parentWeight parent period = (legend.parentWeight parent period).val := rfl

#print axioms scalar_legend_control_unique
#print axioms scalar_legend_control_matrix
#print axioms scalar_legend_control_exists

end ReducibleFlow.Statement
