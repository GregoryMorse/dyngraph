"""Generate source-bound audits for the referee-repaired registry interfaces.

The existing Lean inspectors and official checkers are used unchanged. The
extra self-core program certificate stays in verified support; no original
paper row or exact-family certificate is removed.
"""
from pathlib import Path
import hashlib
import json
import sys
from rfg_enum.build_referee_interfaces import fields, named, PROFILE_PORTS
from rfg_enum.build_referee_series import SERIES_PROGRAMS

FORMAL = Path(__file__).resolve().parent / 'formal'
GS = FORMAL / 'development/grouped_statement'
OUT = FORMAL / 'development/referee_revision'
sys.path.insert(0, str(GS))
from rebalanced_source_inventory import source_declarations

S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'
CARRIERS = [F + name for name in ('finListing', 'permutationOrbitSetoid',
    'sigmaListing', 'sccSetoid', 'graphFamilyPlainSetoid')]
PORTS = {
    'Rooted': [F + 'unitPoolNumericProfile', F + 'numericCycleAnchorSelection'] +
        [F + name for name in PROFILE_PORTS] + [S+'cycleSuccessor'],
    'Structure': [F + name for name in ('finListing', 'permutationOrbitSetoid',
        'protectedOptionLabels', 'rootedFamilySetoid', 'sccSetoid', 'sigmaListing')]
        + [S + name for name in ('barePoleAction', 'ueeSetoid', 'flatStrongNumber')]
        + [S + name for name in SERIES_PROGRAMS],
    'Arithmetic': CARRIERS + [F+'Factorial',F+'ElectionModeValid',F+'cyclicPermutation', S + 'arithmeticData'],
}
CONCRETE = {'Rooted': PORTS['Rooted'], 'Structure': CARRIERS[:3] + [S + 'flatStrongNumber']
        + [S + name for name in SERIES_PROGRAMS],
    'Arithmetic': CARRIERS+[F+'Factorial',F+'ElectionModeValid',F+'cyclicPermutation']}
PROOF_INSTANCES = {'Rooted': [], 'Structure': [], 'Arithmetic': [S+name for name in
    ('finitePartitions','finiteFanBlocks','finitePartitionBlock','gammaOrbitFinite',
     'finiteSomewhereGraphs','finiteTwoRootGraphs','finiteTerminalGraphs')]}
# Author-approved supporting comparisons only; every entry is independently
# checked as an actual theorem on both sides with literally equal full types.
BOUND_HELPERS = {'Rooted': [], 'Structure': [], 'Arithmetic': [
    S+'arithmetic_source_tuple_index_lt',
    S+'arithmetic_census_word_index_lt',
    S+'arithmetic_census_orbit_index_lt']}


def write(name, content):
    path = OUT / name
    path.write_bytes(content.encode('utf-8'))
    return hashlib.sha256(path.read_bytes()).hexdigest()


def names_block(names):
    return '[\n  ' + ',\n  '.join(names) + '\n]'


def main():
    status = json.loads((OUT / 'CANDIDATE_STATUS.json').read_text())
    plans = {}
    for subject in PORTS:
        challenge = 'Referee' + subject + 'Challenge'
        solution = 'Referee' + subject + 'Solution'
        source = (OUT / (challenge + '.lean')).read_text(encoding='utf-8')
        declarations = source_declarations(source)
        if subject == 'Rooted':
            selected = {name for name in declarations if name.startswith(S + 'rooted_')}
        elif subject == 'Structure':
            selected = {S + name for name in status['named_structure_claims']} | {
                S + 'structural_data_package', S + 'flat_strong_family_package'}
        else:
            selected = {S + name for name in status['named_arithmetic_claims']} | {
                S + 'arithmetic_data_unique', S + 'arithmetic_carrier_package'}
        principal = [name for name, kind in declarations.items() if kind == 'theorem' and name in selected]
        assert len(principal) == {'Rooted': 5, 'Structure': 10, 'Arithmetic': 36}[subject]
        # The official Comparator compares the bodies of every reachable
        # non-target constant. Ordinary, explicitly stated helper lemmas are
        # therefore theorem targets too: their statements are compared, and
        # their native proofs still undergo both kernel checks. This does not
        # make them principal paper claims. The three explicitly named bounds
        # have an additional strict kind/type/universe/axiom audit below.
        targets = [name for name, kind in declarations.items()
                   if kind == 'theorem' or name in PROOF_INSTANCES[subject]]
        assert set(BOUND_HELPERS[subject]) <= set(targets)
        additional = ([S + 'ArithmeticCarrierSpecification.mk'] +
            [S + 'PublicationArithmeticData' + str(stage) + suffix
             for stage in range(1, 7) for suffix in ('', '.mk')]) if subject == 'Arithmetic' else []
        names = sorted(set(declarations) | set(additional))
        audit_modules = []
        for side, module in [('Challenge', challenge), ('Native', solution)]:
            audit = 'InspectReferee' + subject + side
            audit_modules.append(audit)
            text = ('module\npublic meta import DeclarationBinderAudit\n'
                'public meta import RegisteredChallengeAudit\n'
                'public meta import RegisteredRecordChallengeAudit\n'
                'public meta import ProofErasedStatementAudit\nimport all ' + module + '\n'
                + ('import all PublicationArithmeticModels\n' if subject=='Arithmetic' and side=='Native' else '') +
                'set_option maxHeartbeats 2000000\n\n'
                '#audit_declaration_binders ' + names_block(names) +
                ' to "referee_' + subject.lower() + '_' + side.lower() + '_types.json"\n')
            if side == 'Challenge':
                if not PORTS[subject]:
                    text += '\n#audit_registered ' + module + ' using []'
                else:
                    text += ('\n#audit_registered_records ' + module + ' using ' +
                        names_block(PORTS[subject]) + ' records ' + names_block(CONCRETE[subject]))
                text += ' to "referee_' + subject.lower() + '_data.json"\n'
            else:
                text += ('\n#audit_proof_erased ' + names_block(targets) +
                    ' to "referee_' + subject.lower() + '_native_axioms.json"\n')
            write(audit + '.lean', text)
        config = dict(challenge_module=challenge, solution_module=solution,
            theorem_names=targets, definition_names=PORTS[subject],
            permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
        write(subject.lower() + '-comparator.json', json.dumps(config, indent=2) + '\n')
        plans[subject] = dict(config=subject.lower() + '-comparator.json',
            principal_targets=principal, supporting_theorem_targets=[name for name in targets if name not in selected],
            supporting_proof_definition_targets=[],
            elaborated_instance_theorems=PROOF_INSTANCES[subject],
            generated_supporting_theorem_targets=[],
            named_bound_theorem_targets=BOUND_HELPERS[subject],
            audit_modules=audit_modules, source_names=names, concrete_ports=CONCRETE[subject])

    # All 91 equations are in the six-stage data TYPE, not in this predicate.
    # Every inhabitant of that independent type is proved equal to the native
    # witness by arithmetic_data_6_unique; the named principal claims are
    # separately compared. No unconstrained computational value is introduced.
    arithmetic = '''module
public import RefereeArithmeticSolution

@[expose] public section
namespace ReducibleFlow.Statement
def RefereeArithmeticDataOutput (candidate : PublicationArithmeticData6) : Prop :=
  ∀ specified : PublicationArithmeticData6, specified = candidate
theorem referee_arithmetic_data_native : RefereeArithmeticDataOutput arithmeticData :=
  arithmetic_data_unique
theorem referee_arithmetic_data_unique (candidate : PublicationArithmeticData6)
    (specified : RefereeArithmeticDataOutput candidate) : candidate = arithmeticData :=
  (specified arithmeticData).symm
end ReducibleFlow.Statement
'''
    write('RefereeArithmeticBinding.lean', arithmetic)
    bindings = {
        F + 'unitPoolNumericProfile': ('UnitProfileOutput', 'unit_profile'),
        F + 'numericCycleAnchorSelection': ('AnchorSelectionOutput', 'anchor_selection'),
        S + 'cycleSuccessor': ('CycleSuccessorOutput', 'cycle_successor_output'),
        F + 'Factorial': ('FactorialProgramOutput', 'factorial_program_output'),
        F + 'ElectionModeValid': ('ModeSelectorOutput', 'mode_selector_output'),
        F + 'cyclicPermutation': ('CyclicPermutationOutput', 'cyclic_permutation_output'),
        F + 'finListing': ('FinListingOutput', 'fin_listing_output'),
        F + 'permutationOrbitSetoid': ('OrbitSetoidOutput', 'orbit_setoid_output'),
        F + 'protectedOptionLabels': ('OptionLabelsOutput', 'option_labels_output'),
        F + 'rootedFamilySetoid': ('RootedSetoidOutput', 'rooted_setoid_output'),
        F + 'sccSetoid': ('SCCSetoidOutput', 'scc_setoid_output'),
        F + 'sigmaListing': ('SigmaListingOutput', 'sigma_listing_output'),
        S + 'barePoleAction': ('PoleLabelsOutput', 'pole_labels_output'),
        S + 'ueeSetoid': ('UEESetoidOutput', 'uee_setoid_output'),
        S + 'flatStrongNumber': ('FlatStrongProgramOutput', 'flat_strong_program_output'),
        S + 'arithmeticData': ('RefereeArithmeticDataOutput', 'referee_arithmetic_data'),
        F + 'graphFamilyPlainSetoid': ('PlainFamilySetoidOutput', 'plain_family_setoid_output'),
    }
    bindings.update({F+name:('profile_output_'+name,'profile_'+name) for name in PROFILE_PORTS})
    bindings.update({S+name:(predicate,prefix) for name,(predicate,prefix,_) in SERIES_PROGRAMS.items()})
    for subject in ('Rooted', 'Structure', 'Arithmetic'):
        roots = list(plans[subject]['principal_targets'])
        if subject == 'Structure':
            roots += [S + name for name in ('selfcore_family_package',
                'selfcore_output_native', 'selfcore_output_unique', 'referee_full_publication_scope')]
        triples = []
        for port in PORTS[subject]:
            specification, prefix = bindings[port]
            native = prefix + '_native' if prefix else 'flat_strong_family_package'
            unique = prefix + '_unique' if prefix else 'flat_strong_number_output_unique'
            triples.append('    ⟨``' + port + ', ``' + S + specification + ',\n      ``' +
                S + native + ', ``' + S + unique + '⟩')
        module = 'InspectReferee' + subject + 'Ports'
        text = ('module\npublic meta import SpecifiedValueStatementAudit\n'
            + ('public meta import InspectRefereeArithmeticKernelTypes\n' if subject=='Arithmetic' else '') +
                'import all ' + ('RefereeArithmeticBinding' if subject == 'Arithmetic'
                            else 'Referee'+subject+'Solution') + '\n'
            + ('import all PublicationArithmeticModels\n' if subject=='Arithmetic' else '')
            + ('import all RefereePublicationScope\n' if subject == 'Structure' else '') +
            'set_option maxHeartbeats 2000000\npublic meta section\nopen Lean Meta Elab Command\n\n'
            'elab "#audit_referee_ports" : command => do\n'
            '  let roots : Array Name := #[\n    ' + ',\n    '.join('``' + n for n in roots) + ']\n'
            '  let bindings : Array SpecifiedValueBinding := #[\n' + ',\n'.join(triples) + ']\n'
            '  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)\n'
            '  IO.FS.writeFile "referee_' + subject.lower() + '_ports.json" report.pretty\n\n'
            '#audit_referee_ports\n')
        write(module + '.lean', text)
        plans[subject]['port_module'] = module
    # Direct full-model import restores the real theorem bodies rather than
    # module-interface proof stubs. This is an audit/export context, not an
    # import into the independent mathematical Challenge.
    helper_audit = '''module
public meta import Lean
import all RefereeArithmeticSolution
import all PublicationArithmeticModels
set_option maxHeartbeats 2000000
public meta section
open Lean Elab Command

elab "#check_referee_bound_helpers" : command => do
  let source ← liftIO <| Lean.importModules
    #[{module := `RefereeArithmeticChallenge, importAll := true}] (← getOptions)
  let native ← getEnv
  let names : Array Name := #[
'''
    helper_audit += ',\n'.join('    ``'+name for name in BOUND_HELPERS['Arithmetic'])+']\n'
    helper_audit += '''  let mut rows : Array Json := #[]
  for name in names do
    if name.toString.contains "._proof_" || name.toString.startsWith "_private." then
      throwError "Only explicitly named public bounds are allowed: {name}"
    unless (← Lean.withEnv source <| Lean.findDeclarationRangesCore? name).isSome do
      throwError "Challenge helper has no compiler-backed declaration range: {name}"
    let some (.thmInfo input) := source.find? name
      | throwError "Source helper is not an actual theorem: {name}"
    let some (.thmInfo output) := native.find? name
      | throwError "Native helper is not an actual theorem: {name}"
    unless input.levelParams == output.levelParams && input.type == output.type do
      throwError "Bound helper full type/universe mismatch: {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unpermitted native helper axiom: {name}"
    rows := rows.push <| Json.mkObj [
      ("name",toJson name.toString), ("source_kind",toJson "theorem"),
      ("native_kind",toJson "theorem"), ("exact_type_equal",Json.bool true),
      ("source_declaration_range",Json.bool true),
      ("universe_parameters_equal",Json.bool true),
      ("native_axioms",toJson (axioms.map Name.toString))]
  IO.FS.writeFile "referee_generated_helper_targets.json" (Json.mkObj [
    ("source_module",toJson "RefereeArithmeticChallenge"),
    ("native_context",toJson "InspectRefereeHelperTargets"),
    ("native_model_body_import",toJson "PublicationArithmeticModels"),
    ("all_helpers_checked",Json.bool true), ("helpers",Json.arr rows)]).pretty

#check_referee_bound_helpers
'''
    write('InspectRefereeHelperTargets.lean',helper_audit)
    plans['Arithmetic']['generated_helper_audit_module']='InspectRefereeHelperTargets'
    generated = (GS / 'InspectGeneratedPropositionSupport.lean').read_text(encoding='utf-8')
    generated = generated.replace('RebalancedRootedSolution', 'RefereeRootedSolution')
    generated = generated.replace('RebalancedStructureSolution', 'RefereeStructureSolution')
    generated = generated.replace('PublicationArithmeticSolution', 'RefereeArithmeticSolution')
    generated = generated.replace('rebalanced_', 'referee_')
    generated = generated.replace('generated_proposition_support.json', 'referee_generated_support.json')
    write('InspectRefereeGeneratedSupport.lean', generated)
    models = (GS / 'arithmetic_theory/PublicationArithmeticModels.lean').read_text(encoding='utf-8')
    record = models[models.index('structure PublicationArithmetic where'):models.index('\nend ReducibleFlow.Statement')]
    _, members = fields(record)
    members = [(name, typ) for name, typ in members if name != 'arithmeticPrefix']
    assert len(members) == 40
    scope = '''module
public import RefereeRootedSolution
public import RefereeStructureSolution
public import RefereeArithmeticSolution
public import FinalPublicationScope

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
universe u v w

def referee_arithmetic_record : PublicationArithmetic where
  arithmeticPrefix := arithmeticData
'''
    scope += ''.join('  ' + name + ' := ' + named(name) + '\n' for name, _ in members)
    scope += '''
theorem referee_full_publication_scope : FinalPublicationScope.{u,v,w} :=
  final_publication_scope_from_interfaces
    ⟨rooted_identities, ⟨rooted_labeled_counts, rooted_exit_counts⟩, rooted_unlabeled_counts⟩
    ⟨rooted_normal_form⟩
    ⟨every_root_geometry, single_entry_and_reversal, sharp_edge_bound,
      every_root_species, unique_entry_species, support_structure,
      rooted_cycle_index, unpointed_cycle_index⟩
    selfcore_family_package flat_strong_family_package referee_arithmetic_record
    structural_supporting_package recurrence_fuel_laws legacy_dp_statistics_package

#print axioms referee_full_publication_scope
end ReducibleFlow.Statement
'''
    write('RefereePublicationScope.lean', scope)
    write('InspectRefereePublicationScope.lean', '''module
public meta import ProofErasedStatementAudit
import all RefereePublicationScope
set_option maxHeartbeats 2000000
#audit_proof_erased [
  ReducibleFlow.Statement.referee_arithmetic_record,
  ReducibleFlow.Statement.referee_full_publication_scope
] to "referee_full_scope.json"
''')
    kernel_types = '''module
public meta import Lean
import all RefereeArithmeticSolution
set_option maxHeartbeats 2000000
public meta section
open Lean Meta Elab Command

/- Raw printer receipts retain instance witnesses and matcher names. This
   separate audit constructs actual equality proofs for the complete types;
   addDecl checks Eq.refl in Lean's kernel. It never changes the Challenge,
   the imported environment's matcher cache, or a permitted axiom. -/
elab "#audit_referee_kernel_types" : command => do
  let opts ← getOptions
  if opts.getBool `debug.skipKernelTC false then
    throwError "Kernel checking must be enabled"
  let source ← liftIO <| Lean.importModules
    #[{ module := `RefereeArithmeticChallenge, importAll := true }] opts
  let names : Array Name := #[
'''
    kernel_types += ',\n'.join('    ``' + name for name in plans['Arithmetic']['source_names']) + ']\n'
    kernel_types += '''  let rows ← liftTermElabM do
    let mut rows : Array Json := #[]
    for index in [:names.size] do
      let name := names[index]!
      let some input := source.find? name | throwError "Missing source type {name}"
      let native ← getConstInfo name
      unless input.levelParams == native.levelParams do
        throwError "Different universe parameters: {name}"
      let equality ← mkEq input.type native.type
      let reflexivity ← mkEqRefl input.type
      let certificate := Name.str `ReducibleFlow.Statement ("referee_type_equality_" ++ toString index)
      let declaration : Declaration := .thmDecl {
        name := certificate
        levelParams := native.levelParams
        type := equality
        value := reflexivity
      }
      addDecl declaration (forceExpose := true)
      let axioms ← Lean.collectAxioms certificate
      unless axioms.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
        throwError "Prohibited axiom in type certificate {certificate}"
      rows := rows.push (Json.mkObj [("name", toJson name.toString),
        ("certificate", toJson certificate.toString),
        ("axioms", toJson (axioms.map Name.toString))])
    return rows
  IO.FS.writeFile "referee_arithmetic_kernel_types.json" (Json.mkObj [
    ("all_types_kernel_checked", Json.bool true),
    ("source_module", toJson "RefereeArithmeticChallenge"),
    ("native_module", toJson "RefereeArithmeticSolution"),
    ("raw_type_receipts_retained", Json.bool true),
    ("certificates", Json.arr rows)]).pretty

#audit_referee_kernel_types
'''
    write('InspectRefereeArithmeticKernelTypes.lean', kernel_types)
    (OUT/'negative_controls').mkdir(exist_ok=True)
    negative_name='negative_controls/KernelTypeEqualityMustFail.lean'
    negative_hash=write(negative_name, '''module
public meta import Lean
public meta section
open Lean Meta Elab Command
elab "#reject_false_type_certificate" : command => do
  liftTermElabM do
    let wanted ← mkEq (mkConst ``Nat) (mkConst ``Bool)
    let wrong ← mkEqRefl (mkConst ``Nat)
    let declaration : Declaration := .thmDecl {
      name := `referee_bad_type_certificate
      levelParams := []
      type := wanted
      value := wrong
    }
    addDecl declaration (forceExpose := true)
#reject_false_type_certificate
''')
    from rfg_enum.generate_formal_paper_map import write_link_audit
    write_link_audit()
    plan = dict(subjects=plans, ports=PORTS, concrete_ports=CONCRETE,
        kernel_type_negative_control=dict(path=negative_name,sha256=negative_hash),
        auditor_modules=['DeclarationBinderAudit', 'RegisteredChallengeAudit',
            'RegisteredRecordChallengeAudit', 'SpecifiedValueStatementAudit'],
        inspector_source_sha256={name: hashlib.sha256((GS / (name + '.lean')).read_bytes()).hexdigest()
            for name in ('DeclarationBinderAudit', 'RegisteredChallengeAudit',
                'RegisteredRecordChallengeAudit', 'SpecifiedValueStatementAudit', 'ProofErasedStatementAudit')},
        generated_support_module='InspectRefereeGeneratedSupport',
        reconstruction_modules=['RefereePublicationScope', 'InspectRefereePublicationScope', 'InspectRefereePaperLinks'],
        preserved_original_paper_rows=74, preserved_exact_family_certificates=37,
        extra_selfcore_program_certificate='Fully proved supporting material, not a count-only registry claim',
        source_sha256={path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in OUT.glob('*.lean') if not path.name.startswith('Transparent')})
    write('AUDIT_PLAN.json', json.dumps(plan, indent=2) + '\n')
    print({subject: len(value['source_names']) for subject, value in plans.items()})


if __name__ == '__main__':
    main()
