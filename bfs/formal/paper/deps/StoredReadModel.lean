module
public import StoredExtract
public import RootIdentity
public import RootHeader

@[expose] public section

namespace DynamicLexBFS.StoredReadModel
open History CertificateHeap
variable {α : Type}

theorem equiv_nodes {h other : Tree α} (he : Equiv h other) :
    Size.nodes h = Size.nodes other := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [Size.nodes,ihl,ihr]

def extract (state : StoredMachine.State α) (fuel memberFuel : Nat) :
    Option (Tree α) × Nat :=
  StoredExtract.read state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1

theorem extract_correct_cost (state : StoredMachine.State α) (seen : List α)
    (h : Tree α) (fuel memberFuel : Nat) (hm : StoredMachine.Model state seen h)
    (hs : RootHeader.Safe state.base.certificate 1)
    (hf : Size.nodes h ≤ fuel) (hn : (vertices h).length ≤ memberFuel) :
    ∃ out, (extract state fuel memberFuel).1 = some out ∧ Equiv out h ∧
      (extract state fuel memberFuel).2 ≤ 6*(Size.nodes h+(vertices h).length) := by
  obtain ⟨cells,order,shape,hbase,he⟩ := hm.2
  obtain ⟨_,data,hh⟩ := hs
  have hroot := RootIdentity.zero_parent_root state.base.certificate shape hbase.certificate
    hbase.footprint 1 data hh
  have hnodes : (handles shape).length = Size.nodes h :=
    (CertificateHeap.interpret_nodes cells shape).symm.trans (equiv_nodes he)
  have hvertices : (vertices (interpret cells shape)).length = (vertices h).length := he.vertices.length_eq
  have hd := StoredExtract.read_correct_cost state.base.certificate.heap state.base.partition.members.links
    cells shape 0 0 fuel memberFuel hbase.certificate.stored
    (fun c => hbase.partition.members.2 c)
    (by rw [hnodes]; exact hf)
    (fun c hc => Nat.le_trans (StoredExtract.cell_length_bound cells shape c hc)
      (by rw [hvertices]; exact hn))
  rw [hroot] at hd
  have hw := StoredExtract.interpret_weight_bound cells shape
  rw [hnodes,hvertices] at hw
  refine ⟨interpret cells shape,hd.1,he,?_⟩
  change (StoredExtract.read state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1).2 ≤ _
  have hb := hd.2
  omega

end DynamicLexBFS.StoredReadModel
