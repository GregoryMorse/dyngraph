module
public import PaperWholeSpaceOwnedRead

@[expose] public section

/-! Whole-call D4 supporting proofs: node deletion releases its attached
header, and the actual child-field clear has the same owned-store result.
Algorithmic frame observations follow that same recursion. -/
namespace DynamicLexBFS.PaperWholeSpaceOwnedClear
open History CertificateHeap PaperWholeSpaceOwned PaperWholeSpaceOwnedRead

theorem stores_with (source : LeafMachine.State Nat) (out : CertificateReclaim.Stores Nat) :
    stores (withStores source out)=out := rfl
theorem with_same (source : LeafMachine.State Nat) : withStores source (stores source)=source := by
  cases source;rename_i base visited completed;cases base;rfl
theorem with_with (source : LeafMachine.State Nat) (first last : CertificateReclaim.Stores Nat) :
    withStores (withStores source first) last=withStores source last := rfl
theorem pack_node_with (source : LeafMachine.State Nat) (out : CertificateReclaim.Stores Nat) (node : Node Nat) :
    packNode (withStores source out) node=packNode source node := rfl

theorem map_put {α β : Type} (f : Nat → Option α) (i : Nat) (value : Option α) (g : α → β) :
    (fun j => (put f i value j).map g)=put (fun j => (f j).map g) i (value.map g) := by
  funext j
  by_cases same : j=i
  · simp only [put,ite_eq_left same]
  · simp only [put,ite_eq_right same]

theorem erase_nodes (state : State) (i : Nat) (data : Data Nat) :
    (eraseRoot state i data).nodes=put state.nodes i none := by cases data <;> rfl
theorem erase_first (state : State) (i : Nat) (data : Data Nat) :
    (eraseRoot state i data).first=state.first := by cases data <;> rfl
theorem erase_last (state : State) (i : Nat) (data : Data Nat) :
    (eraseRoot state i data).last=state.last := by cases data <;> rfl
theorem source_erase_heap (state : CertificateReclaim.Stores Nat) (i : Nat) (data : Data Nat) :
    (CertificateReclaim.eraseRoot state i data).heap=CertificateHeap.write state.heap i none := by cases data <;> rfl

theorem erase_commutes (V : List Nat) (source : LeafMachine.State Nat) (i : Nat) (data : Data Nat) :
    eraseRoot (pack V source) i data=pack V (withStores source (CertificateReclaim.eraseRoot (stores source) i data)) := by
  apply state_ext
  · rw [erase_nodes]
    change put (fun j => (source.base.certificate.heap j).map (packNode source)) i none=
      fun j => ((CertificateReclaim.eraseRoot (stores source) i data).heap j).map (packNode source)
    rw [source_erase_heap]
    exact (map_put source.base.certificate.heap i none (packNode source)).symm
  · cases data with
    | cell c => rfl
    | branch _ _ _ _ => rfl
    | done v time =>
      change put (fun j => if j∈V then some (packVertex source j) else none) v
          ((if v∈V then some (packVertex source v) else none).map (fun vertex => {vertex with done:=none}))=
        fun j => if j∈V then some {packVertex source j with done:=CertificateReclaim.eraseDone source.done v j} else none
      funext j
      by_cases same : j=v
      · subst j
        by_cases member : v∈V
        · simp only [put,CertificateReclaim.eraseDone,ite_true,ite_eq_left member,Option.map_some]
        · simp only [put,CertificateReclaim.eraseDone,ite_true,ite_eq_right member,Option.map_none]
      · by_cases member : j∈V
        · simp only [put,CertificateReclaim.eraseDone,ite_eq_right same,ite_eq_left member]
          rfl
        · simp only [put,CertificateReclaim.eraseDone,ite_eq_right same,ite_eq_right member]
  · cases data <;> rfl
  · exact erase_first _ _ _
  · exact erase_last _ _ _

theorem released_node (state : State) (i : Nat) (data : Data Nat) : (eraseRoot state i data).nodes i=none := by
  rw [erase_nodes]
  change (if i=i then none else state.nodes i)=none
  rw [ite_eq_left rfl]

theorem released_cell (state : State) (i c : Nat) : (eraseRoot state i (.cell c)).cell c=none := by
  change (if c=c then none else state.cell c)=none
  rw [ite_eq_left rfl]

theorem released_header (state : State) (i c : Nat) : cellHeader (eraseRoot state i (.cell c)) c=none := by
  unfold cellHeader
  rw [released_cell]
  rfl

theorem clear_commutes (V : List Nat) (fuel i : Nat) (source : LeafMachine.State Nat) :
    clear fuel i (pack V source)=pack V (withStores source (CertificateReclaim.clear fuel i (stores source)).1) := by
  induction fuel generalizing i source with
  | zero => simp only [clear,CertificateReclaim.clear,with_same]
  | succ fuel ih =>
    cases found : source.base.certificate.heap i with
    | none =>
      have found' : (stores source).heap i=none:=found
      simp only [clear,node_exact,found,CertificateReclaim.clear,found',with_same]
    | some old =>
      have found' : (stores source).heap i=some old:=found
      cases data : old.data with
      | cell c =>
        simp only [clear,node_exact,found,CertificateReclaim.clear,found',data]
        exact erase_commutes V source i (.cell c)
      | done v time =>
        simp only [clear,node_exact,found,CertificateReclaim.clear,found',data]
        exact erase_commutes V source i (.done v time)
      | branch kind time left right =>
        have first:=ih left source
        have second:=ih right (withStores source (CertificateReclaim.clear fuel left (stores source)).1)
        simp only [clear,node_exact,found,CertificateReclaim.clear,found',data]
        rw [first,second,erase_commutes]
        simp only [stores_with,with_with]

theorem clear_frames (frames fuel i : Nat) (source : CertificateReclaim.Stores Nat) :
    ∀ point,point∈clearFrames frames fuel i source → point≤frames+(CertificateReclaim.clear fuel i source).2+1 := by
  induction fuel generalizing frames i source with
  | zero =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    change frames≤frames+0+1;omega
  | succ fuel ih =>
    cases found : source.heap i with
    | none =>
      intro point member
      simp only [clearFrames,found,List.mem_singleton] at member
      subst point
      simp only [CertificateReclaim.clear,found];omega
    | some old =>
      cases data : old.data with
      | cell c =>
        intro point member
        simp only [clearFrames,found,data,List.mem_singleton] at member
        subst point
        simp only [CertificateReclaim.clear,found,data];omega
      | done v time =>
        intro point member
        simp only [clearFrames,found,data,List.mem_singleton] at member
        subst point
        simp only [CertificateReclaim.clear,found,data];omega
      | branch kind time left right =>
        have first:=ih (frames+1) left source
        have second:=ih (frames+1) right (CertificateReclaim.clear fuel left source).1
        intro point member
        simp only [clearFrames,found,data,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
        simp only [CertificateReclaim.clear,found,data]
        rcases member with rfl | tail
        · omega
        · rcases tail with middle | same
          · rcases middle with h | h
            · have bound:=first point h;omega
            · have bound:=second point h;omega
          · subst point;omega

theorem clear_frames_nodes (source : CertificateReclaim.Stores Nat) (shape : Shape Nat) (parent born fuel : Nat)
    (represented : CertificateHeap.Rep source.heap parent born shape) (unique : (handles shape).Nodup)
    (enough : CertificateReclaim.depth shape≤fuel) :
    ∀ point,point∈clearFrames 0 fuel (root shape) source → point≤4*(handles shape).length+1 := by
  have cost:=(CertificateReclaim.clear_correct_cost source shape parent born fuel represented unique enough).2
  intro point member
  have actual:=clear_frames 0 fuel (root shape) source point member
  omega

end DynamicLexBFS.PaperWholeSpaceOwnedClear
