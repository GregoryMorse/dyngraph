"""Assemble the next independent mathematical interface without changing old receipts."""
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
target=root/'expanded'
target.mkdir(exist_ok=True)
base=root/'GraphDefinitions.lean.txt'
parts=['module\npublic import Mathlib.SetTheory.Cardinal.Finite\npublic import Mathlib.Data.Nat.Choose.Sum\n',
       '/-! Combined mathematical interface under development; not yet whole-paper coverage. -/\n',
       '@[expose] public section\nnoncomputable section\n',base.read_text(encoding='utf-8'),
       (root/'GraphGeometryDefinitions.lean.txt').read_text(encoding='utf-8')]
extra='''
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v=block}
def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}
abbrev ProtectedLocalRoot (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop) :=
  {v : PartitionBlock partition block // allowed v ∧
    (block=Quotient.mk partition a → v.val=a) ∧ (block=Quotient.mk partition b → v.val=b)}
def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}
abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}
/-- Exactly one entering edge, rather than merely one entering target. -/
def ElectionOriginalUniqueEntryEdge {V : Type} (E : V → V → Prop) : Prop :=
  Strong E ∧ ∀ root t, t≠root → ∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V, (¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd) → other=edge
end ReducibleFlow.Formal
'''
parts.append(extra)
for name in ['CountingModels','PopulationSums','WeightedModels','ProtectedModels','GeometryModels','UEEModels','TerminalModels']:
    text=(root/(name+'.lean')).read_text(encoding='utf-8')
    text=text[text.index('namespace ReducibleFlow.Statement'):]
    if name=='PopulationSums':
        text=text[:text.index('theorem listing_sum')]+'end ReducibleFlow.Statement\n'
    if name=='UEEModels':
        start=text.index('  iseqv :=')
        end=text.index('\ndef ueeRooted',start)
        text=text[:start]+'  iseqv := by sorry\n'+text[end:]
    parts.append(text)
old=(root/'build_grouped_fragment.py').read_text(encoding='utf-8')
oldclaims=old.split("claims='''",1)[1].split("'''",1)[0]
parts += ['\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n',
          oldclaims[:oldclaims.rindex('end ReducibleFlow.Statement')]]
for package,name in [('WeightedPackages','mass_package'),('ProtectedPackages','protected_package'),
                     ('GeometryPackages','geometry_package'),('UEEPackages','uee_package'),
                     ('TerminalPackages','fan_package')]:
    text=(root/(package+'.lean')).read_text(encoding='utf-8')
    start=text.index('theorem '+name)
    statement=text[start:text.index(' := by',start)]
    parts.append(statement+' := by sorry\n')
parts.append('''
theorem uee_isomorphism (V : Type) (first second : {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}) :
    (ueeSetoid V).r first second ↔ Nonempty (GraphIso first.val second.val) := by sorry
theorem quotient_zero (den num : RationalSeries) : sQuotient den num 0=num 0 := by sorry
theorem quotient_succ (den num : RationalSeries) (n : Nat) : sQuotient den num (n+1)=
    num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum := by sorry
theorem log_zero (content : RationalSeries) : sLog content 0=0 := by sorry
theorem log_succ (content : RationalSeries) (n : Nat) : sLog content (n+1)=
    content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum := by sorry
end ReducibleFlow.Statement
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
theorem publication_return_internal (E : V → V → Prop) (S : V → Prop) (b a d : {w // S w}) :
    returnRelation E S b (some a) (some d) ↔ E a.val d.val := by sorry
theorem publication_return_exit (E : V → V → Prop) (S : V → Prop) (b a : {w // S w}) :
    returnRelation E S b (some a) none ↔ ∃ w, ¬S w ∧ E a.val w := by sorry
theorem publication_return_entry (E : V → V → Prop) (S : V → Prop) (b d : {w // S w}) :
    returnRelation E S b none (some d) ↔ d=b := by sorry
theorem publication_return_none (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    ¬returnRelation E S b none none := by sorry
theorem block_vertex_none {S : V → Prop} {a : V} : blockVertex S a=none ↔ S a := by sorry
theorem block_vertex_some (S : V → Prop) (a : {w // ¬S w}) : blockVertex S a.val=some a := by sorry
theorem publication_merge_relation (R : Setoid V) (p v x y : V) :
    (mergePartition R p v).r x y ↔ MergeRelation R p v x y := by sorry
theorem publication_discrete_relation (x y : V) : (discretePartition V).r x y ↔ x=y := by sorry
end ReducibleFlow.Formal
''')
claim='\n'.join(parts)
(target/'ExpandedChallenge.lean').write_bytes(claim.encode())
(target/'ExpandedSolution.lean').write_bytes(b'module\npublic import ProtectedPackages\npublic import GeometryPackages\npublic import UEEPackages\npublic import TerminalPackages\n')
packages=['identity','structural','edge','terminal','labeled','election','moment','series','mass','protected','geometry','uee','fan']
helpers=['rooted_iso_refl','rooted_iso_symm','rooted_iso_trans','sameSCC_refl','sameSCC_symm','sameSCC_trans',
         'publication_return_internal','publication_return_exit','publication_return_entry','publication_return_none',
         'block_vertex_none','block_vertex_some','publication_merge_relation','publication_discrete_relation']
config=dict(challenge_module='ExpandedChallenge',solution_module='ExpandedSolution',
    theorem_names=['ReducibleFlow.Statement.'+n+'_package' for n in packages]+
        ['ReducibleFlow.Formal.'+n for n in helpers]+
        ['ReducibleFlow.Statement.'+n for n in ['uee_isomorphism','quotient_zero','quotient_succ','log_zero','log_succ']],
    definition_names=['ReducibleFlow.Formal.returnRelation','ReducibleFlow.Formal.blockVertex',
                      'ReducibleFlow.Formal.mergePartition','ReducibleFlow.Formal.discretePartition',
                      'ReducibleFlow.Statement.ueeSetoid','ReducibleFlow.Statement.sQuotient','ReducibleFlow.Statement.sLog'],
    permitted_axioms=['propext','Quot.sound','Classical.choice'])
(target/'comparator.json').write_bytes((json.dumps(config,indent=2)+'\n').encode())
inputs=['GraphDefinitions.lean.txt','GraphGeometryDefinitions.lean.txt','CountingModels.lean',
        'PopulationSums.lean','WeightedModels.lean','ProtectedModels.lean','GeometryModels.lean',
        'UEEModels.lean','TerminalModels.lean','WeightedPackages.lean','ProtectedPackages.lean',
        'GeometryPackages.lean','UEEPackages.lean','TerminalPackages.lean',
        'build_grouped_fragment.py','build_expanded_fragment.py']
report=dict(whole_paper_complete=False,packages=len(packages),supporting_theorems=len(helpers)+5,
    lines=len(claim.splitlines()),bytes=len(claim.encode()),sha256=hashlib.sha256(claim.encode()).hexdigest(),
    inputs={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in inputs})
(target/'BUILD_REPORT.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
constraints={
    'ReducibleFlow.Formal.returnRelation':['ReducibleFlow.Formal.publication_return_'+suffix for suffix in ['internal','exit','entry','none']],
    'ReducibleFlow.Formal.blockVertex':['ReducibleFlow.Formal.block_vertex_'+suffix for suffix in ['none','some']],
    'ReducibleFlow.Formal.mergePartition':['ReducibleFlow.Formal.publication_merge_relation'],
    'ReducibleFlow.Formal.discretePartition':['ReducibleFlow.Formal.publication_discrete_relation'],
    'ReducibleFlow.Statement.ueeSetoid':['ReducibleFlow.Statement.uee_isomorphism'],
    'ReducibleFlow.Statement.sQuotient':['ReducibleFlow.Statement.quotient_zero','ReducibleFlow.Statement.quotient_succ'],
    'ReducibleFlow.Statement.sLog':['ReducibleFlow.Statement.log_zero','ReducibleFlow.Statement.log_succ']}
assert set(constraints)==set(config['definition_names'])
assert all(set(names)<=set(config['theorem_names']) for names in constraints.values())
(target/'CONSTRAINED_IMPLEMENTATIONS.json').write_bytes((json.dumps(constraints,indent=2)+'\n').encode())
print(json.dumps(report,indent=2))
assert report['lines']<=1000 and report['bytes']<=100*1024
