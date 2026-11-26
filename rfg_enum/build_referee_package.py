"""Build the private referee PDF/source package; run under memory_exec.py.

No paper input is added to public code artifacts. Requires an existing MiKTeX
installation; automatic package installation and shell escape are disabled.
The source ZIP is made from exactly the inputs used in the isolated build.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import zipfile

import fitz

REPO = Path(__file__).resolve().parents[1]
STEM = 'reducibleflowgraphenumeration'
INPUTS = ('appendix_algorithms.tex', 'appendix_moments.tex', 'biblio.bib',
    'equivariant_elections.tex', 'header_statistics.tex', 'inverse_t2_recurrence.tex',
    'peel_theorem.tex', STEM+'.tex', 'two_root_recurrence.tex', 'validation_ledger.tex',
    'formal_map.tex')
BASELINE_NAME = 'referee_history/20261111_1cca664eb1_source.zip'
BASELINE_SHA256 = '54c338b723aec9f07dcb99a299abb28dc3a472aa13f2b2d03a8a935e9e50f7fa'
SNAPSHOT_DATE = '2026-11-18'
RESPONSE = 'REFEREE_RESPONSE_20261112.txt'
SNAPSHOT_HEADING = 'PRIVATE REFEREE SNAPSHOT -- ' + SNAPSHOT_DATE


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def math_environments(text):
    return re.findall(r'\\begin\{(theorem|lemma|proposition|corollary|definition|proof)\}'
        r'(.*?)\\end\{\1\}', text.replace('\r\n', '\n'), re.S)


def package_existing(paper):
    """Refresh artifact references without recompiling unchanged manuscript inputs."""
    manifest_path = paper/'REFEREE_MANIFEST.json'
    manifest = json.loads(manifest_path.read_text())
    report_path = paper/'referee_20261111/BUILD_REPORT.json'
    report = json.loads(report_path.read_text())
    assert report['success'] is True
    if (REPO/'rfg_enum/formal/palomar/ACTIVE_RELEASE.json').is_file():
        from rfg_enum.validate_referee_release import validate
        validate()
    # The public artifact commit can follow the unchanged PDF build. Record
    # that current commit when rebinding hashes, without claiming a recompile.
    current_commit = subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip()
    manifest['local_code_commit'] = current_commit
    report['local_code_commit'] = current_commit
    assert manifest['original_74_statement_labels_preserved'] is True
    assert all(sha(paper/name) == digest for name,digest in manifest['source_inputs'].items())
    assert sha(paper/manifest['pdf']['path']) == manifest['pdf']['sha256'] == report['pdf_sha256']
    shipping_path = REPO/'artifacts/rfge_supplement_manifest.json'
    shipping = json.loads(shipping_path.read_text())
    assert shipping['schema'] == 'rfge_manuscript_free_artifacts_v2' and shipping['integrity_only'] is True
    expected = {'artifacts/rfge_supplement_'+variant+'.zip' for variant in ('slim','full')}
    assert {row['path'] for row in shipping['artifacts']} == expected
    for row in shipping['artifacts']:
        assert sha(REPO/row['path']) == row['sha256']
    manifest['code_artifacts'] = {row['path']:row['sha256'] for row in shipping['artifacts']}
    manifest['artifact_shipping_index'] = dict(path=shipping_path.relative_to(REPO).as_posix(),
        sha256=sha(shipping_path))
    manifest_path.write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
    readme_path = paper/'REFEREE_README.txt'
    readme = readme_path.read_text(encoding='utf-8')
    if manifest['snapshot_date'] == SNAPSHOT_DATE and not readme.startswith(SNAPSHOT_HEADING):
        readme_path.write_text(re.sub(r'^PRIVATE REFEREE SNAPSHOT -- [^\n]+', SNAPSHOT_HEADING,
                                     readme, count=1), encoding='utf-8')
    target = paper/(STEM+'_referee.zip')
    staged = target.with_suffix('.zip.tmp')
    names = list(manifest['source_inputs'])+[STEM+'.pdf','REFEREE_MANIFEST.json','REFEREE_README.txt']
    if (paper/RESPONSE).is_file():
        names.append(RESPONSE)
        manifest['referee_response'] = dict(path=RESPONSE,sha256=sha(paper/RESPONSE))
        manifest_path.write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
    with zipfile.ZipFile(staged,'w',zipfile.ZIP_DEFLATED) as archive:
        for name in names:
            archive.write(paper/name,name)
    with zipfile.ZipFile(staged) as archive:
        assert archive.testzip() is None
        assert all(hashlib.sha256(archive.read(name)).hexdigest() == sha(paper/name) for name in names)
    staged.replace(target)
    report.update(referee_zip_sha256=sha(target),artifact_metadata_refreshed_without_recompile=True,
        artifact_shipping_index=manifest['artifact_shipping_index'])
    report_path.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(success=True,PDF_or_manuscript_changed=False,
        artifact_metadata_refreshed=True,referee_zip_sha256=sha(target)),indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex-bin', type=Path)
    parser.add_argument('--package-only', action='store_true',
        help='Refresh code-artifact bindings only, requiring an unchanged successful paper build')
    args = parser.parse_args()
    paper = REPO/'enum_paper'
    assert paper.is_dir(), 'Private manuscript directory is required'
    if args.package_only:
        package_existing(paper)
        return
    assert args.tex_bin is not None, '--tex-bin is required for a full manuscript build'
    audit = paper/'referee_20261111'
    audit.mkdir(exist_ok=True)
    pdflatex, bibtex = [args.tex_bin/(name+'.exe') for name in ('pdflatex', 'bibtex')]
    assert pdflatex.is_file() and bibtex.is_file()
    revised = (REPO/'rfg_enum/formal/palomar/ACTIVE_RELEASE.json').is_file()
    if revised:
        from rfg_enum.validate_referee_release import validate
        validate()
    report = dict(date=SNAPSHOT_DATE, success=False, commands=[],
        public_CI_or_Palomar_registration_claimed=False, external_submission=False)
    report['local_code_commit'] = subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip()
    # Name the exact pre-referee baseline. Editorial proof changes are now
    # authorized, but every original theorem label must remain represented.
    # Do not relabel this as an unchanged-statement/proof snapshot.
    previous = paper/(STEM+'_arxiv.zip')
    baseline = paper/BASELINE_NAME
    assert sha(baseline) == BASELINE_SHA256, 'Pre-referee baseline changed'
    changes, before_labels, after_labels = [], set(), set()
    with zipfile.ZipFile(baseline) as archive:
        for name in INPUTS:
            if not name.endswith('.tex') or name == 'formal_map.tex':
                continue
            old = math_environments(archive.read(name).decode('utf-8'))
            new = math_environments((paper/name).read_text(encoding='utf-8'))
            assert len(old) == len(new), (name,'Mathematical environment removed or added')
            for index, (first,second) in enumerate(zip(old,new)):
                for environment, labels in ((first,before_labels),(second,after_labels)):
                    if environment[0] in ('theorem','lemma','proposition','corollary'):
                        # The first label names the theorem; later labels
                        # may name equations inside its statement.
                        labels.update(re.findall(r'\\label\{([^}]+)\}',environment[1])[:1])
                if first != second:
                    changes.append(dict(file=name,environment_index=index,kind=second[0],
                        labels=re.findall(r'\\label\{([^}]+)\}',second[1]),
                        before_sha256=hashlib.sha256(first[1].encode()).hexdigest(),
                        after_sha256=hashlib.sha256(second[1].encode()).hexdigest()))
    assert len(before_labels) == 74 and before_labels == after_labels
    report['comparison_baseline'] = dict(path=BASELINE_NAME,sha256=BASELINE_SHA256,
        source_commit='1cca664eb1',date='2026-11-11 before second-round referee repairs')
    report['original_74_statement_labels_preserved'] = True
    report['changed_mathematical_environments'] = changes
    report['comparison_normalization'] = 'CRLF/LF line endings only; changed proof prose is reported, not called unchanged'
    ledger = json.loads((REPO/'rfg_enum/oeis_proof_ledger.json').read_text())
    from rfg_enum import core
    assert all(core.oeis_formal_status(p['key']).startswith(
        'exact entry/counting/native evaluator certificate independently Lean verified')
        for p in core.OEIS_PROPOSALS)
    report['proof_ledger_summary'] = ledger['summary']
    oeis_families = ledger['families'].values()
    oeis_status = dict(
        published=sum(row['public_authorship_confirmed'] for row in oeis_families),
        proposed=sorted(row['oeis_id'] for row in oeis_families if row['oeis_status'] == 'proposed'),
        unassigned_families=sum(not row['oeis_id'] for row in oeis_families))
    try:
        with tempfile.TemporaryDirectory(prefix='isolated-build-', dir=audit) as temp:
            folder = Path(temp)
            for name in INPUTS:
                shutil.copyfile(paper/name, folder/name)
            commands = [[str(pdflatex), '-disable-installer', '-no-shell-escape',
                '-interaction=nonstopmode', '-halt-on-error', '-file-line-error', STEM+'.tex'],
                [str(bibtex), STEM]]
            for command in (commands[0], commands[1], commands[0], commands[0]):
                start = time.monotonic()
                result = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, text=True, encoding='utf-8', errors='replace', timeout=120)
                report['commands'].append(dict(executable=Path(command[0]).name,
                    exit_code=result.returncode, seconds=round(time.monotonic()-start, 2),
                    output_tail=result.stdout[-1800:]))
                assert result.returncode == 0, result.stdout[-5000:]
            log = (folder/(STEM+'.log')).read_text(encoding='utf-8', errors='replace')
            warnings = [line for line in log.splitlines() if re.search(
                r'Overfull|Underfull|undefined|multiply defined|Rerun to get|LaTeX Error', line)]
            report['final_log_findings'] = warnings
            assert not warnings, warnings
            pdf_path = folder/(STEM+'.pdf')
            with fitz.open(pdf_path) as pdf:
                texts = [page.get_text() for page in pdf]
                assert not any('??' in text for text in texts), 'Unresolved printed reference'
                normalized = [' '.join(text.split()) for text in texts]
                assert any('37 catalogue families' in text for text in normalized)
                assert not any('29 assigned' in text for text in normalized)
                for aid in ('A401993', 'A401994', 'A401995', 'A402354', 'A402355', 'A402357'):
                    assert any(aid in text for text in texts), aid
                fonts = {entry[0] for page in pdf for entry in page.get_fonts(full=True)}
                assert all(pdf.extract_font(xref)[3] for xref in fonts), 'Unembedded font program'
                render_pages = {0}
                for phrase in ('Formal verification and release scope.', 'Reducible counting sequences.',
                               'Reproducibility.', 'Proof-status ledger.', 'Guide to the formal proofs'):
                    render_pages.update(i for i, text in enumerate(texts) if phrase in text)
                # Include the table's preceding page if a float crosses pages.
                render_pages.update(max(0, i-1) for i, text in enumerate(texts)
                                    if 'Reducible counting sequences.' in text)
                renders = []
                for index in sorted(render_pages):
                    target = audit/('page-%02d.png' % (index+1))
                    pdf[index].get_pixmap(matrix=fitz.Matrix(1.35, 1.35)).save(target)
                    renders.append(target.relative_to(paper).as_posix())
                report.update(pages=len(pdf), all_font_programs_embedded=True, rendered_pages=renders)
            assert all(sha(folder/name) == sha(paper/name) for name in INPUTS), \
                'A manuscript input changed during the isolated build; rerun from a stable snapshot'
            for name in (STEM+'.pdf', STEM+'.bbl'):
                shutil.copyfile(folder/name, paper/name)
            names = list(INPUTS)+[STEM+'.bbl']
            manifest = dict(snapshot_date=SNAPSHOT_DATE, purpose='Private final-referee draft',
                source_inputs={name:sha(paper/name) for name in names},
                pdf=dict(path=STEM+'.pdf', sha256=sha(paper/(STEM+'.pdf'))),
                comparison_baseline=report['comparison_baseline'],
                mathematical_statement_and_proof_text_changed=bool(changes),
                changed_mathematical_environments=changes,
                original_74_statement_labels_preserved=True,
                verification_scope=('Fresh pinned enumeration build, exact declaration/data-port audits and official Comparator/default-kernel/NanoDa checks of all three repaired interfaces; not a public CI pass or Python-interpreter certificate.'
                    if revised else 'Existing source-bound Lean kernel evidence and refreshed exact-family bindings; not a new Lean build or Python-interpreter certificate.'),
                local_code_commit=report['local_code_commit'],public_commit_pushed=False,
                oeis=oeis_status,
                release_status='Referee snapshot; public release pin, clean-build CI and three Palomar registrations pending.',
                code_artifacts={name:sha(REPO/name) for name in
                    ('artifacts/rfge_supplement_slim.zip','artifacts/rfge_supplement_full.zip')},
                proof_ledger_sha256=sha(REPO/'rfg_enum/oeis_proof_ledger.json'))
            (paper/'REFEREE_MANIFEST.json').write_text(json.dumps(manifest, indent=2)+'\n', encoding='utf-8')
            if (paper/RESPONSE).is_file():
                manifest['referee_response'] = dict(path=RESPONSE,sha256=sha(paper/RESPONSE))
                (paper/'REFEREE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
            verification_text = (
                'The repaired registry interfaces pass source-bound type/data-port audits,\n'
                'the official Comparator, Lean default kernel and pinned NanoDa; the\n'
                'canonical enumeration source layout has a fresh passing build.\n'
                'These are local/server checks, not a public CI or registry acceptance.\n'
                if revised else
                'The revised registry interfaces are still under verification; retained\n'
                'native-library evidence is not a new registry or clean-build pass.\n')
            readme = (SNAPSHOT_HEADING+'\n\n'
                'The PDF and the twelve compilation inputs in this package match.\n'
                'To rebuild: pdflatex reducibleflowgraphenumeration.tex; bibtex\n'
                'reducibleflowgraphenumeration; then run pdflatex twice more.\n'
                'The supplied .bbl permits compilation without running BibTeX.\n\n'
                'Comparison baseline: 11 November 2026, commit 1cca664eb1,\n'
                'pre-second-round-referee source ZIP with SHA-256\n'
                +BASELINE_SHA256+'\n'
                'This revision changes proof exposition, terminology, disclosures and\n'
                'the proof-status ledger and repairs all 74 semantic proof links.\n'
                'The compact printed guide points to native Solution theorems; the\n'
                'complete crosswalk is in PAPER_FORMAL_MAP.json in the code supplement.\n'
                'All original theorem labels remain; changed environments are hashed\n'
                'individually in REFEREE_MANIFEST.json, not described as unchanged.\n'
                'All 37 catalogue entries are published on OEIS and implemented in jOEIS.\n\n'
                'Code, exact term tables and Lean sources/receipts are supplied separately\n'
                'in rfge_supplement_slim.zip or rfge_supplement_full.zip. Both contain the\n'
                'complete mathematical formalization; the full bundle additionally contains\n'
                'recomputable refined-table caches. Their SHA-256s are in REFEREE_MANIFEST.json.\n'
                'The certificates concern mathematical source-domain algorithms, not CPython.\n'
                +verification_text+
                'Public clean-build CI and three Palomar registrations remain pending.\n'
                'This package is for refereeing, not a claim of final arXiv release clearance.\n')
            (paper/'REFEREE_README.txt').write_text(readme, encoding='utf-8')
            for target, files in [(previous, names),
                    (paper/(STEM+'_referee.zip'), names+[STEM+'.pdf','REFEREE_MANIFEST.json','REFEREE_README.txt']+
                     ([RESPONSE] if (paper/RESPONSE).is_file() else []))]:
                staged = target.with_suffix('.zip.tmp')
                with zipfile.ZipFile(staged, 'w', zipfile.ZIP_DEFLATED) as archive:
                    for name in files:
                        archive.write(paper/name, name)
                with zipfile.ZipFile(staged) as archive:
                    assert archive.testzip() is None
                    assert all(hashlib.sha256(archive.read(name)).hexdigest() == sha(paper/name) for name in files)
                staged.replace(target)
            report.update(success=True, source_zip_sha256=sha(previous),
                referee_zip_sha256=sha(paper/(STEM+'_referee.zip')), pdf_sha256=sha(paper/(STEM+'.pdf')))
    finally:
        (audit/'BUILD_REPORT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k != 'commands'}, indent=2))


if __name__ == '__main__':
    main()
