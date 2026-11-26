module
public import PaperVerifierMeter

@[expose] public section

/-! Stable grouping with complete list/control words and dictionary requests.
The key and every bucket are explicitly reversed once. Their total lengths
are derived for the actual accumulator; a pre-grouped input is not assumed. -/
namespace DynamicLexBFS.PaperRecordingGroups
open PaperVerifierMeter
variable {α : Type}

def reverseInto {β : Type} : List β → List β → Result (List β)
  | [],tail => ⟨tail,64,0⟩
  | v::vs,tail =>
      let out := reverseInto vs (v::tail)
      ⟨out.value,out.words+64,out.requests⟩

theorem reverse_refines {β : Type} (L tail : List β) :
    (reverseInto L tail).value=L.reverse++tail ∧ units (reverseInto L tail) ≤ 128*L.length+64 := by
  induction L generalizing tail with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have ht := ih (v::tail)
    refine ⟨?_,?_⟩
    · change (reverseInto vs (v::tail)).value=(v::vs).reverse++tail
      simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using ht.1
    · simp only [reverseInto,units,List.length_cons]
      simp only [units] at ht
      omega

def push (s : FringeGrouping.State α) (z : α × Nat) : Result (FringeGrouping.State α) :=
  let already := s.seen z.2
  let previous := s.bucket z.2
  ⟨⟨if already then s.keys else z.2::s.keys,
    fun k => if k=z.2 then true else s.seen k,
    fun k => if k=z.2 then z.1::previous else s.bucket k⟩,64,4⟩

theorem push_refines (s : FringeGrouping.State α) (z : α × Nat) :
    (push s z).value=FringeGrouping.add s z ∧ units (push s z) ≤ 128 := by
  refine ⟨?_,by change 68 ≤ 128; decide⟩
  dsimp only [push,FringeGrouping.add]
  congr 1
  funext k
  by_cases he : k=z.2
  · subst k; rfl
  · simp only [he,ite_false]

def accumulate : List (α × Nat) → FringeGrouping.State α → Result (FringeGrouping.State α)
  | [],s => ⟨s,64,0⟩
  | z::zs,s =>
      let first := push s z
      let tail := accumulate zs first.value
      ⟨tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem accumulate_refines (xs : List (α × Nat)) (s : FringeGrouping.State α) :
    (accumulate xs s).value=FringeGrouping.accumulate xs s ∧
      units (accumulate xs s) ≤ 256*xs.length+64 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons z zs ih =>
    have hf := push_refines s z
    have ht := ih (FringeGrouping.add s z)
    refine ⟨?_,?_⟩
    · simp only [accumulate,hf.1,ht.1,FringeGrouping.accumulate]
    · simp only [accumulate,hf.1,units,List.length_cons]
      simp only [units] at hf ht
      omega

def mass (bucket : Nat → List α) (keys : List Nat) : Nat :=
  (keys.map (fun k => (bucket k).length)).sum

def emit (bucket : Nat → List α) : List Nat → Result (List (Nat × List α))
  | [] => ⟨[],64,0⟩
  | k::ks =>
      let members := reverseInto (bucket k) []
      let tail := emit bucket ks
      ⟨(k,members.value)::tail.value,members.words+tail.words+64,members.requests+tail.requests+1⟩

theorem emit_refines (bucket : Nat → List α) (keys : List Nat) :
    (emit bucket keys).value=keys.map (fun k => (k,(bucket k).reverse)) ∧
      units (emit bucket keys) ≤ 512*(keys.length+mass bucket keys+1) := by
  induction keys with
  | nil => exact ⟨rfl,by change 64 ≤ 512; decide⟩
  | cons k ks ih =>
    have hm := reverse_refines (bucket k) []
    refine ⟨?_,?_⟩
    · simp only [emit,hm.1,List.append_nil,ih.1,List.map_cons]
    · simp only [emit,units,List.length_cons,mass,List.map_cons,List.sum_cons]
      simp only [units,mass] at hm ih
      omega

def group (xs : List (α × Nat)) : Result (List (Nat × List α)) :=
  let s := accumulate xs FringeGrouping.empty
  let keys := reverseInto s.value.keys []
  let out := emit s.value.bucket keys.value
  ⟨out.value,s.words+keys.words+out.words+64,s.requests+keys.requests+out.requests⟩

theorem group_refines (xs : List (α × Nat)) :
    (group xs).value=FringeGrouping.groups xs ∧ units (group xs) ≤ 2048*(xs.length+1) := by
  let s := FringeGrouping.accumulate xs FringeGrouping.empty
  have ha := accumulate_refines xs FringeGrouping.empty
  have hk := reverse_refines s.keys []
  have he := emit_refines s.bucket s.keys.reverse
  have hl : s.keys.length ≤ xs.length := by
    simpa only [FringeGrouping.groups,List.length_map,List.length_reverse] using FringeGrouping.groups_length_le xs
  have hm : mass s.bucket s.keys.reverse=xs.length := by
    simpa only [FringeGrouping.groups,mass,List.map_map,Function.comp_def,List.length_reverse] using FringeGrouping.groups_mass xs
  dsimp only [s] at hk he hl hm
  refine ⟨?_,?_⟩
  · simp only [group,ha.1,hk.1,List.append_nil,he.1,FringeGrouping.groups]
  · simp only [group,ha.1,hk.1,List.append_nil,units]
    simp only [units,List.length_reverse,hm] at ha hk he
    omega

def collect (owner : α → Option Nat) : List α → Result (List (α × Nat))
  | [] => ⟨[],64,0⟩
  | v::vs =>
      let entry := owner v
      let tail := collect owner vs
      ⟨match entry with | none => tail.value | some c => (v,c)::tail.value,
        tail.words+64,tail.requests+1⟩

theorem collect_refines (owner : α → Option Nat) (neighbors : List α) :
    (collect owner neighbors).value=(NeighborGroups.collect owner neighbors).1 ∧
      units (collect owner neighbors) ≤ 128*neighbors.length+64 ∧
      (collect owner neighbors).value.length ≤ neighbors.length := by
  induction neighbors with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide,Nat.le_refl _⟩
  | cons v vs ih =>
    cases he : owner v with
    | none =>
      refine ⟨?_,?_,?_⟩
      · simp only [collect,NeighborGroups.collect,he,ih.1]
      · simp only [collect,units,List.length_cons]
        simp only [units] at ih
        omega
      · simp only [collect,he,List.length_cons]
        omega
    | some c =>
      refine ⟨?_,?_,?_⟩
      · simp only [collect,NeighborGroups.collect,he,ih.1]
      · simp only [collect,units,List.length_cons]
        simp only [units] at ih
        omega
      · simp only [collect,he,List.length_cons]
        omega

end DynamicLexBFS.PaperRecordingGroups
