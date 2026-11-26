"""Render the mathematical counting fragment; it is not a whole-paper release."""
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
header='''module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
/-!
# Grouped mathematical counting interfaces (development fragment)
Only canonical Mathlib is imported. The finite graph populations, reductions,
recurrences and boundary conditions are explicit. This fragment does not yet
cover the complete paper; GROUPED_PACKAGE_PLAN.json records the remaining scope.
-/
@[expose] public section
noncomputable section
'''
body=(root/'CountingModels.lean').read_text(encoding='utf-8')
body=body[body.index('namespace ReducibleFlow.Statement'):]
assert body.rstrip().endswith('end ReducibleFlow.Statement')
body=body[:body.rindex('end ReducibleFlow.Statement')]
claims='''
/-- Equivariant loop/entry bijection and all labeled and unlabeled count identities. -/
theorem identity_package : IdentitySpecification := by sorry
/-- The semantic equivalences are on every finite graph, not just enumerated examples. -/
theorem structural_package : StructuralSpecification := by sorry
/-- Sharp edge bound and the independent doubled-tree equality witnesses. -/
theorem edge_package : EdgeSpecification := by sorry
/-- Terminal degrees and their exact factorial count. The weighted second-moment
recurrence is a separate remaining package. -/
theorem terminal_package : TerminalSpecification := by sorry
/-- One common reachable table supplies the rooted, source and endpoint counts. -/
theorem labeled_package : ∃ B D A G H T F,
    LabeledSpecification B D A G H ∧ SinkSpecification A T ∧ ExitSpecification A F := by sorry
/-- Both modes of source-SCC header election have the stated two-colour recurrence. -/
theorem election_package (mode : ElectionMode) : ∃ B D, ElectionSpecification mode B D := by sorry
/-- Moments, inversion, total mass, endpoint moments and the no-single-header theorem. -/
theorem moment_package : MomentSpecification := by sorry
/-- Unique all-root species solution, with its physical graph coefficients. -/
theorem series_package : ∃ tau marked blockSeries, SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by sorry
end ReducibleFlow.Statement
'''
target=root/'grouped'
target.mkdir(exist_ok=True)
text=header+(root/'GraphDefinitions.lean.txt').read_text(encoding='utf-8')+'\n'+body+claims
(target/'GroupedChallenge.lean').write_bytes(text.encode())
solution='''module
public import CountingPackages
/-! Proof entry point for the grouped mathematical development fragment. -/
'''
(target/'GroupedSolution.lean').write_bytes(solution.encode())
names=['identity','structural','edge','terminal','labeled','election','moment','series']
helpers=['rooted_iso_refl','rooted_iso_symm','rooted_iso_trans','sameSCC_refl','sameSCC_symm','sameSCC_trans']
config=dict(challenge_module='GroupedChallenge',solution_module='GroupedSolution',
    theorem_names=['ReducibleFlow.Statement.'+n+'_package' for n in names]+['ReducibleFlow.Formal.'+n for n in helpers],
    permitted_axioms=['propext','Quot.sound','Classical.choice'])
(target/'comparator.json').write_text(json.dumps(config,indent=2)+'\n',encoding='utf-8')
report=dict(partial_fragment=True,whole_paper_complete=False,lines=len(text.splitlines()),
    bytes=len(text.encode()),sha256=hashlib.sha256(text.encode()).hexdigest(),
    theorem_packages=len(names),supporting_theorems=len(helpers),standard_cardinalities=True,project_challenge_imports=False,
    inputs={p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in
        ['CountingModels.lean','GraphDefinitions.lean.txt','CountingPackages.lean','MathlibAdapter.lean']})
(target/'BUILD_REPORT.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
assert report['lines']<=1000 and report['bytes']<=100*1024
print(json.dumps(report,indent=2))
