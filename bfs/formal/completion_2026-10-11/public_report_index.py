"""Index the existing type-header and quoted axiom-row predicates in one pass."""
import re

TYPE_HEADER=re.compile(r'(?m)^@?([A-Za-z0-9_.]+)(?=[\s:])')
# Lookahead retains overlapping quoted matches, as independent searches did.
AXIOM_ROW=re.compile(r"(?='([A-Za-z0-9_.]+)' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms)))")


def index_reports(types,axioms):
    headers={match.group(1) for match in TYPE_HEADER.finditer(types)}
    rows={}
    for match in AXIOM_ROW.finditer(axioms):
        rows.setdefault(match.group(1),[]).append((match.group(2) or '',match.group(3) or ''))
    return headers,rows
