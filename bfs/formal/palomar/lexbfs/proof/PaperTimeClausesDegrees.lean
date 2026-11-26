module
public import PaperTimeClausesModel

@[expose] public section

/-! Necessary D3 / LEX:thm:complexity dependency: literal n+m and edited
degree identities. Enumeration work is not replaced by a quadratic bound. -/
namespace DynamicLexBFS.PaperTimeClausesDegrees
open History Completion IndexedCost PaperTimeClausesModel

theorem mass_zero (xs : List Nat) : mass (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,ih,Nat.zero_add]

theorem mass_add (f g : Nat → Nat) (xs : List Nat) :
    mass (fun x => f x+g x) xs=mass f xs+mass g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,ih];omega

theorem mass_swap (f : Nat → Nat → Nat) (xs ys : List Nat) :
    mass (fun x => mass (f x) ys) xs=mass (fun y => mass (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [mass];exact (mass_zero ys).symm
  | cons x xs ih => simp only [mass,mass_add,←ih]

theorem filter_mass (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length=mass (fun x => if p x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,List.length_cons,mass,ih] <;> omega

theorem weight_mass (f : Nat → Nat) (xs : List Nat) : Size.weight f xs=mass f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Size.weight,List.map_cons,List.sum_cons,mass]
    rw [←ih]
    rfl

theorem arcs_swap (E : Nat → Nat → Bool) (V : List Nat) : Size.arcs (fun u v => E v u) V=Size.arcs E V := by
  simp only [Size.arcs,weight_mass]
  change mass (fun u => Size.degree (fun x y => E y x) V u) V=mass (fun u => Size.degree E V u) V
  simp only [Size.degree,filter_mass]
  exact mass_swap (fun u v => if E v u then 1 else 0) V V

theorem row_masses (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) V=Size.arcs E V ∧
      mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) V=Size.arcs E V := by
  have forward:=PaperGraphRead.row_inputs graph E model
  have out:=NamedInitial.row_work_arcs E (PaperFirstHitPass.neighbors graph.outgoing) V unique
    (PaperGraphSupport.support_closed E V support) forward.1 forward.2.1
  have reversed : PaperGraphIndex.Model (fun u v => E v u) ⟨graph.incoming,graph.outgoing⟩:=⟨model.2,model.1⟩
  have backward:=PaperGraphRead.row_inputs ⟨graph.incoming,graph.outgoing⟩ (fun u v => E v u) reversed
  have closed : Closed (fun u v => E v u) V:=by intro u _ v arc;exact (support v u arc).1
  have inc:=NamedInitial.row_work_arcs (fun u v => E v u) (PaperFirstHitPass.neighbors graph.incoming) V unique closed backward.1 backward.2.1
  have outEq : mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) V=Size.arcs E V:=by
    rw [←weight_mass];exact out
  have inEq : mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) V=Size.arcs (fun u v => E v u) V:=by
    rw [←weight_mass];exact inc
  exact ⟨outEq,inEq.trans (arcs_swap E V)⟩

theorem volume_global (E : Nat → Nat → Bool) (V before : List Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    volume graph (remaining V before)≤2*graphSize E V := by
  have rows:=row_masses E V graph model support unique
  have count:=List.length_filter_le (fun v => !(before.contains v)) V
  have out:=filter_mass_le (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (fun v => !(before.contains v)) V
  have inc:=filter_mass_le (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (fun v => !(before.contains v)) V
  change (remaining V before).length≤V.length at count
  change mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V before)≤_ at out
  change mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (remaining V before)≤_ at inc
  rw [rows.1] at out;rw [rows.2] at inc
  unfold volume graphSize;omega

theorem initial_volume (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat) (r : Nat)
    (model : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (unique : V.Nodup) (root : r∈V) :
    PaperInitialSearchFacts.volume graph V≤3*graphSize E V := by
  have rows:=row_masses E V graph model support unique
  have nonempty : 1≤V.length:=by cases V with | nil => cases root | cons v vs => simp
  unfold PaperInitialSearchFacts.volume PaperLexCore.initialWork
  rw [rows.1,rows.2]
  unfold graphSize;omega

end DynamicLexBFS.PaperTimeClausesDegrees
