module
public import TerminalPackages

/-! Closed weighted terminal-fan computation. All smaller predecessor
queries are the preceding finite iterate, never supplied terminal counts. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

abbrev ClosedFanLookup := ∀ (V : Type) [Finite V], (V → Nat) → V → V → V → Nat

/-- Complete exterior fan factor, with every possible inner entry and
predecessor queried in the explicitly supplied prior iterate. -/
def closedFanBlock (prior : ClosedFanLookup) {V : Type} [Finite V] (capacity : V → Nat)
    {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        prior {v : V // block.val v} (fun v => capacity v.val) entry ⟨b,block.property.2⟩ p *
          fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val)))

def closedFanStep (prior : ClosedFanLookup) : ClosedFanLookup :=
  fun V _ capacity a b p => if different : b≠a then
    flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        closedFanBlock prior capacity block (fun v => if v=p then 1 else 0)) else 0

/-- Finite iteration starts from the zero predecessor table. -/
def closedFanFuel (fuel : Nat) : ClosedFanLookup :=
  Nat.rec (fun _ _ _ _ _ _ => 0) (fun _ prior => closedFanStep prior) fuel

/-- Physical carrier size is a sufficient uniform fuel bound. -/
def closedFanPredecessor {V : Type} [Finite V] (capacity : V → Nat) (a b p : V) : Nat :=
  closedFanFuel (Nat.card V) V capacity a b p

theorem closed_fan_fuel_exact (fuel : Nat) : ∀ (V : Type) [Finite V]
    (capacity : V → Nat) (a b p : V), Nat.card V≤fuel →
      closedFanFuel fuel V capacity a b p=predecessorMass capacity a b p := by
  induction fuel with
  | zero =>
    intro V finite capacity a b p enough
    letI : Nonempty V := ⟨a⟩
    have positive : 0<Nat.card V := Nat.card_pos
    omega
  | succ fuel ih =>
    intro V finite capacity a b p enough
    change closedFanStep (closedFanFuel fuel) V capacity a b p=_
    unfold closedFanStep
    by_cases different : b≠a
    · rw [dite_eq_left different,fan_package.recurrence V capacity a b p different]
      apply congrArg (fun value => flatFanMass capacity a b different (fun v => if v=p then 1 else 0)+value)
      apply congrArg populationSum
      funext block
      unfold closedFanBlock fanBlockMass
      have children (entry q : {v : V // block.val v}) :
          closedFanFuel fuel {v : V // block.val v} (fun v => capacity v.val)
            entry ⟨b,block.property.2⟩ q=
          predecessorMass (fun v : {v : V // block.val v} => capacity v.val) entry ⟨b,block.property.2⟩ q := by
        have smaller := fan_package.decreases V a b block
        exact ih _ _ _ _ _ (by omega)
      simp only [children]
    · have same : b=a := Classical.not_not.mp different
      subst b
      rw [dite_eq_right (fun impossible => impossible rfl)]
      exact (predecessor_mass_bridge (ordinaryListing V) capacity a a p).symm.trans
        (terminal_predecessor_equal_marks_zero (ordinaryListing V) capacity a p) |>.symm

theorem closed_fan_predecessor_exact {V : Type} [Finite V] (capacity : V → Nat) (a b p : V) :
    closedFanPredecessor capacity a b p=predecessorMass capacity a b p :=
  closed_fan_fuel_exact (Nat.card V) V capacity a b p (Nat.le_refl _)

/-- Every possible predecessor of the first protected root is included. -/
def closedFanTotal {V : Type} [Finite V] (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun p : V => closedFanPredecessor capacity a b p)

theorem closed_fan_total_exact {V : Type} [Finite V] (capacity : V → Nat) (a b : V) :
    closedFanTotal capacity a b=terminalMass capacity a b := by
  simp only [closedFanTotal,closed_fan_predecessor_exact]
  exact fan_package.total V capacity a b

structure ClosedFanSpecification : Prop where
  structureAndCount : TerminalSpecification
  fan : FanSpecification
  fuel : ∀ fuel (V : Type) [Finite V] (capacity : V → Nat) (a b p : V), Nat.card V≤fuel →
    closedFanFuel fuel V capacity a b p=predecessorMass capacity a b p
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    closedFanTotal capacity a b=terminalMass capacity a b

theorem closed_fan_package : ClosedFanSpecification := by
  exact ⟨terminal_package,fan_package,closed_fan_fuel_exact,
    fun V _ capacity a b => closed_fan_total_exact capacity a b⟩

end ReducibleFlow.Statement
