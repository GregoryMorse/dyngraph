"""Keep the two actual source proof prerequisites of literal sigmaListing.

This is a derived source-elaboration manifest, not a modified raw Lean audit.
The frozen preparation rule and its earlier evidence remain unchanged.
"""
from pathlib import Path
import argparse
import hashlib
import json
import prepare_registry_port_report as base

OWNER = 'ReducibleFlow.Formal.sigmaListing'
PREREQUISITES = ['ReducibleFlow.Formal.mem_listSigma','ReducibleFlow.Formal.listSigma_nodup']


def augment(main, support, additional=()):
    assert OWNER not in base.SOURCE_REQUIREMENTS
    source = next(report for report in additional if report['roots'] == PREREQUISITES)
    base.audit_ok(source)
    authoritative = {row['name']:row for row in source['declarations'] if row['name'] in PREREQUISITES}
    assert set(authoritative) == set(PREREQUISITES)
    assert all(row['kind'] == 'theorem' and row['source_module'] == 'SigmaCounting' for row in authoritative.values())
    normalized = set()
    def exact_source_metadata(report):
        rows = []
        for row in report['declarations']:
            if row['name'] in authoritative and row['kind'] == 'other':
                actual = authoritative[row['name']]
                assert row['source_module'] == actual['source_module']
                assert set(row['dependencies']) == set(actual['dependencies'])
                normalized.add(row['name'])
                row = dict(row,kind='theorem')
            rows.append(row)
        return dict(report,declarations=rows)
    base.SOURCE_REQUIREMENTS[OWNER] = PREREQUISITES
    try:
        result = base.augment(exact_source_metadata(main),exact_source_metadata(support),
            tuple(exact_source_metadata(report) for report in additional))
    finally:
        del base.SOURCE_REQUIREMENTS[OWNER]
    result['port_derivation']['literal_sigma_source_proof_prerequisites'] = PREREQUISITES
    result['port_derivation']['source_theorem_kind_from_explicit_current_audit'] = sorted(normalized)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('principal',type=Path)
    parser.add_argument('support',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--source-audit',type=Path,action='append',default=[])
    args = parser.parse_args()
    read = lambda path:json.loads(path.read_text(encoding='utf-8'))
    result = augment(read(args.principal),read(args.support),[read(path) for path in args.source_audit])
    paths = (args.principal,args.support,*args.source_audit,Path(__file__),Path(base.__file__))
    result['port_derivation']['input_sha256'] = {path.name:hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    args.output.write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result['port_derivation']['added_source_dependencies'],indent=2))
