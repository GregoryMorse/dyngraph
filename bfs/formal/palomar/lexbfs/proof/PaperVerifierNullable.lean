module
public import PaperVerifierMapSource

@[expose] public section

/-! Nullable pointer payloads preserve all three cases: a missing key,
a present null pointer, and a present node target. Row encoding is charged. -/
namespace DynamicLexBFS.PaperVerifierNullable
open PaperVerifierMeter

def code : Option Nat → Nat
  | none => 0
  | some n => n+1

def index (M : RawMapCheck.Index Nat (Option Nat)) : RawMapCheck.Index Nat Nat :=
  fun q => (M q).map code

def rows (L : List (Nat × Option Nat)) : List (Nat × Nat) :=
  L.map (fun row => (row.1,code row.2))

def encode : List (Nat × Option Nat) → Result (List (Nat × Nat))
  | [] => ⟨[],64,0⟩
  | (v,b)::tail =>
      let out := encode tail
      ⟨(v,code b)::out.value,out.words+64,out.requests⟩

theorem code_injective (a b : Option Nat) : code a=code b ↔ a=b := by
  cases a <;> cases b <;> simp [code]

theorem lookup_injective (a b : Option (Option Nat)) : a.map code=b.map code ↔ a=b := by
  cases a with
  | none => cases b <;> simp
  | some a => cases b with
    | none => simp
    | some b => simp only [Option.map_some,Option.some.injEq,code_injective]

theorem code_bound (bits width : Nat) (b : Option Nat) (hw : bits+1≤width)
    (hb : ∀ n,b=some n → n<2^bits) : code b<2^width := by
  have hp : 0<2^bits := Nat.two_pow_pos bits
  have hw' := Nat.pow_le_pow_right (by decide : 1≤2) hw
  rw [Nat.pow_succ] at hw'
  cases b with
  | none => simp only [code];omega
  | some n => have hn := hb n rfl;simp only [code];omega

theorem encode_exact (L : List (Nat × Option Nat)) : encode L=⟨rows L,64*(L.length+1),0⟩ := by
  induction L with
  | nil => rfl
  | cons row tail ih =>
    rcases row with ⟨v,b⟩
    simp only [encode,ih,rows,List.map_cons,List.length_cons]
    congr 1 <;> omega

theorem rows_keys (L : List (Nat × Option Nat)) : (rows L).map Prod.fst=L.map Prod.fst := by
  simp only [rows,List.map_map,Function.comp_def]

theorem rows_length (L : List (Nat × Option Nat)) : (rows L).length=L.length := by
  simp only [rows,List.length_map]

theorem rows_bound (bits width : Nat) (L : List (Nat × Option Nat)) (hw : bits+1≤width)
    (hb : ∀ row,row∈L → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits) :
    ∀ row,row∈rows L → row.1<2^bits ∧ row.2<2^width := by
  intro row hr
  obtain ⟨old,hold,he⟩ := List.mem_map.mp hr
  subst row
  exact ⟨(hb old hold).1,code_bound bits width old.2 hw (hb old hold).2⟩

theorem put_transport (M : RawMapCheck.Index Nat (Option Nat)) (v : Nat) (b : Option Nat) :
    index (RawMapCheck.put M v b)=RawMapCheck.put (index M) v (code b) := by
  funext q
  by_cases he : q=v <;> simp only [index,RawMapCheck.put,he,ite_true,ite_false,Option.map_some]

theorem empty_transport : index (fun _ => none)=(fun _ => none) := by rfl

theorem install_transport (M : RawMapCheck.Index Nat (Option Nat)) (L : List (Nat × Option Nat)) :
    (PaperVerifierMaps.install (index M) (rows L)).value=index (PaperVerifierMaps.install M L).value := by
  induction L generalizing M with
  | nil => rw [rows,List.map_nil,PaperVerifierMapSource.install_nil,PaperVerifierMapSource.install_nil]
  | cons row tail ih =>
    rcases row with ⟨v,b⟩
    simp only [rows,List.map_cons,PaperVerifierMapSource.install_cons]
    rw [←put_transport]
    exact ih (RawMapCheck.put M v b)

theorem agrees_transport (expected observed : RawMapCheck.Index Nat (Option Nat)) (domain : List Nat) :
    (PaperVerifierMaps.agrees (index expected) (index observed) domain).value=
      (PaperVerifierMaps.agrees expected observed domain).value := by
  induction domain with
  | nil => rw [PaperVerifierMapSource.agrees_nil,PaperVerifierMapSource.agrees_nil]
  | cons v vs ih =>
    have hi : index observed v=index expected v ↔ observed v=expected v := lookup_injective _ _
    by_cases he : observed v=expected v
    · rw [PaperVerifierMapSource.agrees_equal _ _ v vs (hi.mpr he),PaperVerifierMapSource.agrees_equal _ _ v vs he]
      exact ih
    · rw [PaperVerifierMapSource.agrees_unequal _ _ v vs (fun h => he (hi.mp h)),PaperVerifierMapSource.agrees_unequal _ _ v vs he]

theorem check_transport (domain : List Nat) (expected : RawMapCheck.Index Nat (Option Nat)) (L : List (Nat × Option Nat)) :
    (PaperVerifierMaps.check domain (index expected) (rows L)).value=(PaperVerifierMaps.check domain expected L).value := by
  rw [PaperVerifierMapSource.check_value,PaperVerifierMapSource.check_value,
    PaperVerifierMapSource.keys_exact,PaperVerifierMapSource.keys_exact]
  simp only [rows_keys]
  rw [←empty_transport,install_transport,agrees_transport]

end DynamicLexBFS.PaperVerifierNullable
