"""Expose the uniform algorithm once, without duplicating its scalar recurrence."""
from pathlib import Path
import argparse
import hashlib
import json

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--baseline',type=Path,required=True)
args=parser.parse_args()
root=Path(__file__).resolve().parent
target=root/'uniform'
target.mkdir(exist_ok=True)
baseline=args.baseline
source=(baseline/'expanded/ExpandedChallenge.lean').read_text(encoding='utf-8')
models=(baseline/'CountingModels.lean').read_text(encoding='utf-8')
scalar=models[models.index('/-- The simultaneous labeled recurrence'):models.index('/-- Endpoint variants')]
assert source.count(scalar)==1
source=source.replace(scalar,'')
point=source.index('namespace ReducibleFlow.Statement')
source=source[:point]+(root/'ProgramSyntax.lean.txt').read_text(encoding='utf-8')+'\n'+source[point:]
program=(root/'ProgramModels.lean').read_text(encoding='utf-8')
program=program[program.index('namespace ReducibleFlow.Statement')+len('namespace ReducibleFlow.Statement\n'):]
program=program[:program.rindex('end ReducibleFlow.Statement')]
point=source.index('/-- Equivariant loop/entry bijection')
source=source[:point]+program+'\n'+source[point:]
old='''theorem labeled_package : ∃ B D A G H T F,
    LabeledSpecification B D A G H ∧ SinkSpecification A T ∧ ExitSpecification A F := by sorry'''
proof=(root/'ProgramPackages.lean').read_text(encoding='utf-8')
new=proof[proof.index('theorem executable_labeled_package'):]
new=new[:new.index(' := by')]+' := by sorry'
assert source.count(old)==1
source=source.replace(old,new)
(target/'UniformChallenge.lean').write_bytes(source.encode())
(target/'UniformSolution.lean').write_bytes(b'module\npublic import ProtectedPackages\npublic import GeometryPackages\npublic import UEEPackages\npublic import TerminalPackages\npublic import ProgramPackages\n')
config=json.loads((baseline/'expanded/comparator.json').read_text())
config.update(challenge_module='UniformChallenge',solution_module='UniformSolution')
config['theorem_names']=[name.replace('.labeled_package','.executable_labeled_package') for name in config['theorem_names']]
(target/'comparator.json').write_bytes((json.dumps(config,indent=2)+'\n').encode())
report=dict(whole_paper_complete=False,scalar_recurrence_replaced_by_explicit_uniform_program=True,
    lines=len(source.splitlines()),bytes=len(source.encode()),sha256=hashlib.sha256(source.encode()).hexdigest(),
    baseline_sha256=hashlib.sha256((baseline/'expanded/ExpandedChallenge.lean').read_bytes()).hexdigest(),
    inputs={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in
        ['ProgramModels.lean','ProgramPackages.lean','ProgramSyntax.lean.txt','build_uniform_fragment.py']})
(target/'BUILD_REPORT.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
print(json.dumps(report,indent=2))
assert report['lines']<=1000 and report['bytes']<=102400
