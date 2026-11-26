"""Generate a semantic paper/proof crosswalk, never choose roots by list order."""
from pathlib import Path
import argparse
import hashlib
import json
import re

from rfg_enum.paper_proof_selections import SUPPORT, SUPPORT_NOTES

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT/'formal'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem_signature(text, offset):
    """Stop at the declaration's proof, not an inner let or subtype proof."""
    depth = 0
    for position in range(offset, len(text)):
        character = text[position]
        depth += (character in '([{') - (character in ')]}')
        if not depth and text.startswith(':=', position):
            line_start=max(offset,text.rfind('\n',0,position)+1)
            line = text[line_start:position]
            if re.search(r'\blet\b[^;]*$',line):
                continue
            return text[offset:position].strip()
    raise AssertionError('No theorem proof boundary')


def build_rows():
    coverage = json.loads((FORMAL/'REFEREE_INTERFACE_COVERAGE.json').read_text(encoding='utf-8'))
    proofs = json.loads((FORMAL/'evidence/proof_map.json').read_text(encoding='utf-8'))
    reconciliation = json.loads((FORMAL/'evidence/MIGRATED_NAME_RECONCILIATION.json').read_text(encoding='utf-8'))
    mapped = {row['original_selector']:row for row in reconciliation['mapping']}
    assert len(SUPPORT) == 30

    def library_link(root):
        actual = mapped.get(root) or mapped.get('ReducibleFlow.Formal.'+root)
        assert actual, ('No verified name reconciliation', root)
        path = FORMAL/(actual['module']+'.lean')
        assert path.is_file(), path
        name = actual['actual_name']
        text = path.read_text(encoding='utf-8')
        match = re.search(r'(?m)^(?:(?:public|private|protected|noncomputable) )*'
                          r'(?:theorem|lemma)\s+'+re.escape(name.rsplit('.',1)[-1])+r'\b', text)
        assert match, ('Not a theorem declaration', root, path)
        statement = theorem_signature(text, match.start())
        return dict(declaration=name, file=path.name,
            source_sha256=sha(path), line=text[:match.start()].count('\n')+1,
            statement=statement, statement_sha256=hashlib.sha256(statement.encode()).hexdigest())

    rows = []
    for row in coverage['rows']:
        label = row['id']
        originals = proofs[label]['lean_theorems']
        if row.get('compared_declarations'):
            assert label not in SUPPORT, label
            entry = coverage['entries'][row['entry']]
            links = []
            for name in row['compared_declarations']:
                declaration = name if name.startswith('ReducibleFlow.') else 'ReducibleFlow.Statement.'+name
                name = declaration.rsplit('.',1)[-1]
                inherited = {'flat_strong_family_package':
                    'development/grouped_statement/FlatStrongFamilyPackages.lean'}
                proof_file = inherited.get(name, entry['solution'])
                path = FORMAL/proof_file
                text = path.read_text(encoding='utf-8')
                match = re.search(r'(?m)^theorem '+re.escape(name)+r'\b',text)
                assert match, (label,name)
                statement = theorem_signature(text, match.start())
                links.append(dict(declaration=declaration, file=proof_file,
                    source_sha256=sha(path), line=text[:match.start()].count('\n')+1,
                    statement=statement,
                    statement_sha256=hashlib.sha256(statement.encode()).hexdigest(),
                    untrusted_statement_file=entry['challenge']))
            note = ('Verified native Solution theorem package; the separate Challenge file is '
                    'an untrusted problem statement, not proof evidence.')
            fields = row.get('specification_fields',[])
        else:
            assert label in SUPPORT, ('Missing explicit semantic selection',label)
            links = [library_link(name) for name in SUPPORT[label]]
            note = SUPPORT_NOTES.get(label, 'The selected full mathematical theorem(s) cover this paper statement.')
            fields = []
        rows.append(dict(label=label, primary_root=links[0]['declaration'], file=links[0]['file'],
            proof_links=links, coverage_note=note, specification_fields=fields,
            original_statement_sha256=row['original_statement_sha256'],
            all_proof_roots=originals, planned_registry_role=row['role'],
            selection_method='explicit reviewed semantic selection; no positional fallback'))
    assert len(rows)==74 and len({r['label'] for r in rows})==74
    assert sum(bool(r.get('compared_declarations')) for r in coverage['rows'])==44
    return rows


def write_link_audit():
    """Check actual theorem kinds, complete types and axioms in the native env."""
    links=[link for row in build_rows() for link in row['proof_links']]
    names = sorted({link['declaration'] for link in links})
    modules = sorted({Path(link['file']).stem for link in links})
    roots = ',\n'.join('  '+name for name in names)
    source = '''module
public meta import DeclarationBinderAudit
public meta import ProofErasedStatementAudit
import all RefereePublicationScope
'''+''.join('import all '+module+'\n' for module in modules)+'''
set_option maxHeartbeats 2000000
public meta section
open Lean Elab Command
run_elab do
  let environment ← getEnv
  for name in #[
'''+',\n'.join('    `'+name for name in names)+'''] do
    match environment.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Paper link is not a native theorem: {name}"

#audit_declaration_binders [
'''+roots+'''
] to "referee_paper_links_types.json"
#audit_proof_erased [
'''+roots+'''
] to "referee_paper_links_axioms.json"
'''
    path=FORMAL/'development/referee_revision/InspectRefereePaperLinks.lean'
    path.write_text(source,encoding='utf-8')
    return len(names)


def paper_index():
    # Full 74-row crosswalk is machine-readable. Printed guide names proofs.
    table = [
        ('Rooted counts', 'rooted_labeled_counts', 'W, DAG and flow tables'),
        ('Rooted orbits', 'rooted_unlabeled_counts', 'Burnside enumeration'),
        ('Geometry', 'every_root_geometry', 'RET and SESE'),
        ('Single deletion', 'single_entry_and_reversal', 'SEM and reversal closure'),
        ('Every-root counts', 'every_root_species', 'Labeled species'),
        ('Unlabeled counts', 'unpointed_cycle_index', 'Full cycle-index construction'),
        ('Flat strong graphs', 'flat_strong_family_package', 'Source/sink formula'),
        ('Header moments', 'publication_moments_binomial', 'Binomial moment identity'),
        ('Mass recurrence', 'publication_mass_recurrence', 'All finite label sets and masses'),
        ('Two-root recurrence', 'publication_two_root_recurrence', 'All mass assignments'),
        ('Terminal fans', 'publication_terminal_fan_count', 'Closed fan contribution'),
        ('Equivariant recurrence', 'publication_gamma_recurrence', 'Permutation-fixed mass counts'),
        ('Forest determinant', 'publication_determinant', 'Determinant/tree-sum identity'),
        ('Root elections', 'publication_labeled_elections', 'Both labeled election modes'),
        ('Unlabeled elections', 'publication_producers_classes', 'Both modes, with and without loops'),
    ]
    lines = [r'\clearpage', r'\section{Guide to the formal proofs}\label{app:formal-map}',
        r'The companion supplement contains \path{PAPER_FORMAL_MAP.json}, an explicit',
        'crosswalk for all 74 theorem-level statements. It identifies the full native',
        'proof declarations, source files and statement hashes, retaining every original',
        'proof root. Compound results can require several declarations; no root is',
        'chosen merely by its position in a list. Of the 74 statements, 44 are',
        'represented in the three checked registry interfaces and 30 remain verified',
        'supporting library results. The following short guide names representative',
        'Solution theorems, not the untrusted Challenge placeholders.',
        r'\begingroup\small\setlength{\tabcolsep}{3pt}',
        r'\begin{longtable}{>{\raggedright\arraybackslash}p{.19\linewidth}>{\raggedright\arraybackslash}p{.46\linewidth}>{\raggedright\arraybackslash}p{.28\linewidth}}',
        r'\toprule Topic & Native Solution theorem & Scope\\\midrule\endhead']
    for topic,name,scope in table:
        lines.append(topic+r' & \path{'+name+r'} & '+scope+r'\\')
    lines += [r'\bottomrule\end{longtable}\endgroup',
        'The three Solution entry points are under',
        r'\begin{center}\path{rfg_enum/formal/development/referee_revision/}\end{center}',
        'Some named theorems are imported; the JSON identifies each actual file.',
        'Public CI and registry',
        'acceptance are separate release gates. The original supporting algorithms',
        'and their correctness proofs are included in the library; the JSON gives',
        'their full mathematical links rather than base cases or cache lemmas.', '']
    return '\n'.join(lines)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--review-only', action='store_true', help='Check semantic selections without publishing an index.')
    args=parser.parse_args()
    rows=build_rows()
    if args.review_only:
        print(json.dumps(dict(rows=len(rows), principal=44, support=30,
            selected_proof_declarations=sum(len(r['proof_links']) for r in rows))))
        return
    from rfg_enum.validate_referee_release import validate
    validate()
    audit_path=FORMAL/'development/referee_revision/evidence/referee_paper_links_axioms.json'
    audit=json.loads(audit_path.read_text(encoding='utf-8'))
    names={link['declaration'] for row in rows for link in row['proof_links']}
    assert set(audit['roots'])==names and audit['permitted_axioms_only'] is True
    assert all(set(root['axioms']) <= {'propext','Quot.sound','Classical.choice'} for root in audit['root_axioms'])
    report = dict(schema_version=2, scope='Reviewed mathematical statement-to-proof crosswalk; not an independent proof.',
        semantic_review='Agent review of all 74 rows; no human endorsement claimed.',
        original_proof_map_sha256=sha(FORMAL/'evidence/proof_map.json'),
        selection_source_sha256=sha(Path(__file__).with_name('paper_proof_selections.py')),
        native_link_axiom_audit_sha256=sha(audit_path),
        native_link_type_audit_sha256=sha(FORMAL/'development/referee_revision/evidence/referee_paper_links_types.json'),
        registry_revisions_pending=False, public_CI_or_registry_acceptance_claimed=False, rows=rows)
    (ROOT/'PAPER_FORMAL_MAP.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    paper=ROOT.parent/'enum_paper'
    if paper.is_dir():
        (paper/'formal_map.tex').write_text(paper_index(),encoding='utf-8')
    print(json.dumps(dict(rows=len(rows),all_primary_sources_resolved=True,registry_revisions_pending=False)))


if __name__=='__main__':
    main()
