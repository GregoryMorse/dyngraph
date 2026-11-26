module
public import FlatMarkedRecursiveRowAvoidance
public import FlatMarkedRecursivePortalDegreeCount

@[expose] public section

/-! Whole terminal/ALL-shell forbidden-row fiber refined by the actual first
mark outdegree. The first cone degree replaces its whole cone factor; all
child codes and both kinds of forbidden rows remain in the complete fiber. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedRecursiveAvoidanceFirstDegreeNative (k g : Nat)
    (rest : List (Nat × Nat)) (c excluded t : Nat) : Nat :=
  flatMarkedRecursiveAvoidanceNative rest c excluded *
    (flatMarkedConePortalNative (1+k) t).toNat *
      flatMarkedLimboNative g (c+(rest.map Prod.snd).sum-excluded) *
        (2^(c+(rest.map Prod.snd).sum-excluded)-(if g=0 then 1 else 0))

public theorem firstDegreeAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first=second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public def firstDegreeCastSubsetLabels {A B : Type u} (same : A=B) (chosen : B → Prop) :
    LabelIso {a : A // chosen (Eq.mp same a)} {b : B // chosen b} := by
  cases same
  exact ⟨fun a => a,fun b => b,fun _ => rfl,fun _ => rfl⟩

theorem flat_marked_recursive_row_avoidance_WHOLE_terminal_FIRST_degree_fiber
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0<c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel ((k,g)::rest) allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation)
      (fun code => ((flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).terminal code=terminal ∧
        (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) ∧
        selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
            (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t)⟩ =
      flatMarkedRecursiveAvoidanceFirstDegreeNative k g rest c (selectionSize vertices.elements forbidden) t := by
  let remaining := flatMarkedRootLabelGroups rest c
  let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
  let x := Classical.choose chosen
  have firstPortal : ∀ v, allocation.tag v=some 0 ↔ v=x := (Classical.choose_spec chosen).2.2
  let cones := subtypeListing vertices (fun v => allocation.tag v=some 0 ∨ allocation.tag v=some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v=some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v=none ∨ ∃ n, allocation.tag v=some (n+3))
  let entry := flatMarkedFrameEntry allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
  let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
  let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
  let childAvoid := flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)
  let portal := flatMarkedFramePortal allocation firstPortal
  have childTerminal : ∀ p, forbidden p.val → FlatMarkedTerminalFrameLabel rest tailAllocation.tag p := by
    intro p bad
    change (allocation.tag p.val).map (fun n => n-3)=none ∨
      (allocation.tag p.val).map (fun n => n-3)=some (3*rest.length)
    rcases terminalLabels p.val bad with empty | last
    · rw [empty]; exact Or.inl rfl
    · rw [last]; right
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Option.map_some]
      rfl
  have excludedSame := flat_marked_terminal_forbidden_child_count vertices allocation.tag rest forbidden terminalLabels
  have coneSize := flat_marked_independent_frame_cone_population vertices h x k g remaining allocation firstPortal
  have limboSize := flat_marked_independent_frame_limbo_population vertices h k g remaining allocation
  revert terminal
  rw [flatMarkedRecursiveRowAvoidance.eq_def ((k,g)::rest) c vertices h allocation forbidden]
  dsimp only
  intro terminal
  change childAvoid.Terminal at terminal
  let Code := (childCode : child.Code) × FlatMarkedShellFactorCode
    (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
    (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
  let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((k,g)::rest) c vertices h allocation
  have codes : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code=Code :=
    congrArg FlatMarkedFrameInterpreter.Code expanded
  have degree : ∀ code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code,
      selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v) =
        flatMarkedConePortalDegree cones portal (Eq.mp codes code).2.1 := by
    intro code
    let parts := Eq.mp codes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
    have assembled := firstDegreeAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have marked := congrArg FlatMarkedFrameInterpreter.mark expanded
    change (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark=x at marked
    rw [assembled,marked]
    exact flat_marked_physical_frame_actual_portal_degree vertices shell
  simp only [degree]
  let selected : Code → Prop := fun code =>
    (childAvoid.terminal code.1=terminal ∧ childAvoid.avoids code.1 ∧
      ∀ p, forbidden p.val.val → ¬ code.2.2.2.val p ∧ ∀ l, ¬ code.2.2.1.snd.snd.val p l) ∧
      flatMarkedConePortalDegree cones portal code.2.1=t
  let labels := firstDegreeCastSubsetLabels codes selected
  let full := sigmaListing childListing (fun code => flatMarkedShellFactorListing cones limbos
    (subtypeListing cores (fun p => p=entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal)
  change finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation)
    (fun code => selected (Eq.mp codes code))⟩ = _
  rw [cardinality_bijection _ ⟨subtypeListing full selected⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse]
  let children := subtypeListing childListing (fun code => childAvoid.terminal code=terminal ∧ childAvoid.avoids code)
  let factors := fun code : {code : child.Code // childAvoid.terminal code=terminal ∧ childAvoid.avoids code} =>
    subtypeListing (flatMarkedForbiddenPoolFactorListing cones limbos
      (subtypeListing cores (fun p => p=entry ∨ ¬ Reach (deleteVertex (child.assemble code.val).val entry) child.mark p))
      portal (fun p => forbidden p.val.val)) (fun factor => flatMarkedConePortalDegree cones portal factor.val.1=t)
  have split := cardinality_bijection ⟨subtypeListing full selected⟩ ⟨sigmaListing children factors⟩
    (fun code => ⟨⟨code.val.1,code.property.1.1,code.property.1.2.1⟩,
      ⟨⟨code.val.2,code.property.1.2.2⟩,code.property.2⟩⟩)
    (fun code => ⟨⟨code.1.val,code.2.val.val⟩,
      ⟨code.1.property.1,code.1.property.2,code.2.val.property⟩,code.2.property⟩)
    (fun _ => rfl) (fun _ => rfl)
  rw [split,cardinality_sigma children (fun code => ⟨factors code⟩)]
  have rowCount : ∀ code, finiteCardinality ⟨factors code⟩ =
      (flatMarkedConePortalNative (1+k) t).toNat *
        flatMarkedLimboNative g (c+(rest.map Prod.snd).sum-selectionSize vertices.elements forbidden) *
          (2^(c+(rest.map Prod.snd).sum-selectionSize vertices.elements forbidden)-(if g=0 then 1 else 0)) := by
    intro code
    have counts := flat_marked_recursive_physical_forbidden_pool_counts rest c positive cores entry
      tailAllocation code.val (fun p => forbidden p.val) childTerminal
    let pool := subtypeListing cores (fun p => p=entry ∨ ¬ Reach (deleteVertex (child.assemble code.val).val entry) child.mark p)
    rw [flat_marked_forbidden_pool_WHOLE_degree_native_count cones limbos pool portal (fun p => forbidden p.val.val) t,
      coneSize,limboSize,← flat_marked_forbidden_pool_size pool (fun p => forbidden p.val.val),
      counts.2,excludedSame]
  have constant := List.map_congr_left (l := children.elements) (fun code member => rowCount code)
  rw [constant,sum_map_constant,← cardinality_from_listing ⟨children⟩ children,
    flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber rest c positive cores entry tailAllocation
      (fun p => forbidden p.val) childTerminal terminal,excludedSame]
  unfold flatMarkedRecursiveAvoidanceFirstDegreeNative
  simp only [Nat.mul_assoc]

end ReducibleFlow.Formal

