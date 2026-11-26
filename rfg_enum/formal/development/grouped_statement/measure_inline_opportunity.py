"""Conservative candidate census for readable single-use helper fusion.

This does not inline, remove, reformat or verify any declaration. It excludes
principal roots, recursion, ambiguous short names, multiple callers and proof
or type callers. The signature-line total is only an optimistic opportunity
estimate: beta substitution, capture avoidance and final readable formatting
have not been performed. It is not a lower bound on any other presentation.
"""
from collections import Counter,defaultdict
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parent
DECL=re.compile(r'^(?:@\[[^\n]*\]\s*)?'
    r'(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*'
    r'(def|abbrev|structure|inductive|class|theorem|instance)\s+([^\s(:{]+)',re.M)


def single_call_candidates(literals,rows,principal):
    callers=defaultdict(set)
    leaves=Counter(name.rsplit('.',1)[-1] for name in literals)
    owners=sorted(literals,key=len,reverse=True)
    def owner(name):
        return next((literal for literal in owners if name==literal or name.startswith(literal+'.')),None)
    for name,row in rows.items():
        caller=owner(name)
        if caller is None:
            continue
        for dependency in row['dependencies']:
            if dependency in literals and dependency!=caller:
                callers[dependency].add(caller)
    candidates=[]
    for name,item in literals.items():
        leaf=name.rsplit('.',1)[-1]
        if item['kind'] not in ('def','abbrev') or name in principal or leaves[leaf]!=1:
            continue
        uses=callers[name]
        if len(uses)!=1:
            continue
        target=next(iter(uses))
        if literals[target]['kind'] not in ('def','abbrev'):
            continue
        source,body=item['text'],item['text'].split(':=',1)
        if len(body)!=2 or re.search(r'\b'+re.escape(leaf)+r'\b',body[1]):
            continue
        # Count occurrences only in the actual sole caller, not in proof
        # auxiliaries which the source compiler may regenerate under it.
        occurrences=len(re.findall(r'(?<!\w)'+re.escape(leaf)+r'(?!\w)',literals[target]['text']))
        if occurrences!=1:
            continue
        signature=source[:source.index(':=')]
        candidates.append(dict(helper=name,caller=target,source_lines=len(source.splitlines()),
            signature_lines=len(signature.splitlines()),caller_occurrences=occurrences))
    return sorted(candidates,key=lambda row:(-row['signature_lines'],row['helper']))


def measure(directory):
    directory=Path(directory)
    source=directory/'CoordinatePrincipalChallenge.lean'
    report=directory/'PORT_DEPENDENCIES.json'
    build=directory/'BUILD_REPORT.json'
    read=lambda path:json.loads(path.read_text(encoding='utf-8'))
    sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    spec=read(build)
    assert sha(source)==spec['sha256'] and len(source.read_bytes().splitlines())==spec['lines']
    text=source.read_text(encoding='utf-8')
    spans=list(DECL.finditer(text))
    literals={}
    for index,match in enumerate(spans):
        namespaces=re.findall(r'^namespace (ReducibleFlow\.(?:Formal|Statement))\s*$',text[:match.start()],re.M)
        assert namespaces
        name=namespaces[-1]+'.'+match[2]
        assert name in spec['declarations'] and name not in literals,name
        end=spans[index+1].start() if index+1<len(spans) else len(text)
        literals[name]=dict(kind=match[1],text=text[match.start():end])
    raw=read(report)
    rows={row['name']:row for row in raw['declarations']}
    assert len(rows)==len(raw['declarations'])
    selected=single_call_candidates(literals,rows,set(raw['roots']))
    return dict(source_lines=spec['lines'],literal_declarations=len(literals),
        single_use_computational_candidates=len(selected),
        optimistic_signature_line_total=sum(row['signature_lines'] for row in selected),
        candidates=selected,
        inputs={path.relative_to(ROOT).as_posix():sha(path) for path in (source,report,build,Path(__file__))},
        removes_mathematical_principal_claims=False,source_changed=False,
        beta_substitution_or_capture_avoidance_verified=False,regenerated_size=False,
        minification_performed=False,verification_result=False,lower_bound_on_other_presentations=False)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=ROOT/'coordinate_principal')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    report=measure(args.directory)
    if args.output:
        args.output.write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
    print(json.dumps({key:value for key,value in report.items() if key not in ('candidates','inputs')},indent=2))
